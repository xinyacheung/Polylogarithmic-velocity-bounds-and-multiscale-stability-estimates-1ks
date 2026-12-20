import KS.Stability.Localization.PhysicalGibbsTestCurrents
import KS.Stability.Localization.GibbsTestJets
import KS.Stability.Localization.GibbsActualSmoothedJet
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- A fixed genuine smoothed height tests the limiting solution before
taking the smoothing index to infinity. Every spatial and temporal test jet,
wall or face term and both physical weak forms are supplied here. -/
theorem local_gibbs_actual_test_currents (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L σ : ℕ → ℝ) (a b A : ℝ) (ab : a≤b) (short : b-a≤1)
    (lp : ∀ n,0<L n) (hs : ∀ n,0<σ n) (sq : ∀ n,((L n)^3)⁻¹=(σ n)^2)
    (pos : ∀ n t,t∈Icc a b → 0<epoch n+(r n)^4*(L n*t))
    (sn : Tendsto σ atTop (𝓝 0)) (ratio : Tendsto (fun n => ((r n)^2/L n)/σ n) atTop (𝓝 0)) :
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    (∀ n,(∫ t in a..b,∫ x in (-1:ℝ)..1,(U n t x)^2+((L n)^3)⁻¹*(iteratedDeriv 2 (U n t) x)^2)≤A) →
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    ∀ w : Lp ℝ 4 μ,
      Tendsto (fun n => ∫ z,(U n z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) →
      ∀ (j : ℕ) (k : ℝ→ℝ) (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ),0<s → 2*s<1/2 →
      ContDiff ℝ 4 k → Function.support k⊆Ioo s (2*s) → (∀ᵐ h ∂π,h∈Ioo s (2*s)) →
      (∀ f : ℝ→ℝ,(∫ h,f h ∂π)=∫ h,k h*f h) →
      let H := finiteProtectedHLSlowHeight (φ j) (realφ j) (p j) (epoch j) (x₀ j) (r j) (L j)
      let S := fun t x => ∫ h,H t (x+h) ∂π
      let Sx := fun z : ℝ×ℝ => ∫ h,U j z.1 (z.2+h) ∂π
      ∀ St : ℝ×ℝ→ℝ,ContinuousOn St (Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)) →
      (∀ t∈Ioo a b,∀ x∈Icc (-(1/2):ℝ) (1/2),HasDerivAt (fun t => S t x) (St (t,x)) t) →
      ∀ (τ p₀ : ℝ),0<τ → ∀ (χ ψ : ℝ×ℝ→ℝ),ContDiff ℝ (⊤ : ℕ∞) χ → ContDiff ℝ (⊤ : ℕ∞) ψ →
      tsupport χ⊆Ioo a b ×ˢ Ioo (-(1/2):ℝ) (1/2) → (∀ z,0≤χ z) →
      let E := fun z : ℝ×ℝ => Real.exp ((ψ z-(S z.1 z.2-H a 0))/τ)
      let χt := fun z => fderiv ℝ χ z (1,0)
      let χx := fun z => fderiv ℝ χ z (0,1)
      let ψt := fun z => fderiv ℝ ψ z (1,0)
      let ψx := fun z => fderiv ℝ ψ z (0,1)
      let v := fun z => w z-p₀
      let η := fun z => (v z)^2/2
      let f := fun z => (v z)^3/3
      let b₀ := fun z => ψt z+p₀*ψx z-p₀^2/2
      let q := fun z => ψx z-p₀
      let tErr := fun z => St z+(w z)^2/2
      let xErr := fun z => Sx z-w z
      let D := fun z => χt z+p₀*χx z
      let J := fun z => η z*D z+f z*χx z
      let B := fun z => χ z*(b₀ z+(v z)^2/2)+τ*D z
      let Q := fun z => χ z*(η z*(b₀ z+(v z)^2/2)+f z*(q z-v z))+τ*J z
      (∫ z,E z*(B z-χ z*(tErr z+p₀*xErr z)) ∂μ)=0 ∧
      0≤(∫ z,E z*(Q z-χ z*(η z*tErr z+(p₀*η z+f z)*xErr z)) ∂μ) := by
  intro U cap μ w err j k π _ s sp ss ck supp ps density H S Sx St cSt dSt τ p₀ tp χ ψ cχ cψ cut nn E χt χx ψt ψx v η f b₀ q tErr xErr D J B Q
  obtain ⟨sj,dS⟩ := local_gibbs_actual_smoothed_jet (φ j) (realφ j) (p j) (epoch j) (x₀ j) (r j) (L j)
    a b ab (lp j) (pos j) k π s sp ss ck.continuous supp ps density
  let K := fun (i : ℕ) t => iteratedDeriv i (fun x => χ (t,x)*E (t,x))
  let T := fun t x => E (t,x)*(χt (t,x)+χ (t,x)*(ψt (t,x)-St (t,x))/τ)
  obtain ⟨C,cT,dx,dt,wall,face,kn,first⟩ := local_gibbs_test_jets a b (-(1/2)) (1/2) (H a 0) τ tp χ ψ cχ cψ cut nn
    S (fun t x => St (t,x)) (fun t x => Sx (t,x)) sj cSt dSt dS
  have loc : ∀ᵐ z ∂μ,z.1∈Icc a b := by
    dsimp only [μ]; rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono (fun z hz => mem_Icc_of_Ioc hz.1)
  exact local_physical_gibbs_test_currents φ realφ p epoch x₀ r L σ a b A ab short lp hs sq pos sn ratio
    K T C cT (fun i hi t ht x _ => dx i hi t ht x) dt (fun i _ => wall i) face (fun t _ x _ => kn t x) cap w err τ p₀ tp
    χ χt χx E ψt ψx St Sx (loc.mono fun z hz => ⟨rfl,first z.1 hz z.2⟩)
end KS.Stability
