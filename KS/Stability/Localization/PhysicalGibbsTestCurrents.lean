import KS.Stability.Localization.PhysicalCenteredWeakForms
import KS.Stability.Localization.CenteredGibbsTestExpansion
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- The actual product-measure weak forms give both constant transport
and centered entropy for every physical test and contact speed. -/
theorem local_physical_gibbs_test_currents (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L σ : ℕ → ℝ) (a b A : ℝ) (ab : a≤b) (short : b-a≤1)
    (lp : ∀ n,0<L n) (hs : ∀ n,0<σ n) (sq : ∀ n,((L n)^3)⁻¹=(σ n)^2)
    (pos : ∀ n t,t∈Icc a b → 0<epoch n+(r n)^4*(L n*t))
    (sn : Tendsto σ atTop (𝓝 0)) (ratio : Tendsto (fun n => ((r n)^2/L n)/σ n) atTop (𝓝 0))
    (K : ℕ → ℝ → ℝ → ℝ) (Kt : ℝ → ℝ → ℝ)
    (cK : ∀ i≤4,ContinuousOn (Function.uncurry (K i)) (Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)))
    (cKt : ContinuousOn (Function.uncurry Kt) (Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)))
    (kdx : ∀ i<4,∀ t∈Icc a b,∀ y∈Icc (-(1/2):ℝ) (1/2),HasDerivAt (K i t) (K (i+1) t y) y)
    (kdt : ∀ t∈Icc a b,∀ y∈Icc (-(1/2):ℝ) (1/2),HasDerivAt (fun z => K 0 z y) (Kt t y) t)
    (walls : ∀ i<4,∀ t∈Icc a b,K i t (-(1/2))=0 ∧ K i t (1/2)=0)
    (faces : ∀ y,K 0 b y=0 ∧ K 0 a y=0)
    (test : ∀ t∈Icc a b,∀ y∈Icc (-(1/2):ℝ) (1/2),0≤K 0 t y) :
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    (∀ n,(∫ t in a..b,∫ x in (-1:ℝ)..1,(U n t x)^2+((L n)^3)⁻¹*(iteratedDeriv 2 (U n t) x)^2)≤A) →
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    ∀ w : Lp ℝ 4 μ,
      Tendsto (fun n => ∫ z,(U n z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) →
      ∀ (τ p₀ : ℝ),0<τ → ∀ (χ χt χx E ψt ψx St Sx : ℝ×ℝ→ℝ),
      (∀ᵐ z ∂μ,Kt z.1 z.2=E z*(χt z+χ z*(ψt z-St z)/τ) ∧ K 1 z.1 z.2=E z*(χx z+χ z*(ψx z-Sx z)/τ)) →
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
  intro U cap μ w err τ p₀ tp χ χt χx E ψt ψx St Sx jac v η f b₀ q tErr xErr D J B Q
  have bounded (i : ℕ) (hi : i≤4) : ∃ V : ℝ,0≤V ∧ ∀ t∈Icc a b,∀ x∈Icc (-(1/2):ℝ) (1/2),|K i t x|≤V := by
    obtain ⟨V,hV⟩ := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (cK i hi).abs |>.bddAbove
    refine ⟨max 0 V,le_max_left ..,fun t ht x hx => ?_⟩
    exact (hV ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (le_max_right ..)
  obtain ⟨M₀,m₀,k₀⟩ := bounded 0 (by decide)
  obtain ⟨M₂,m₂,k₂⟩ := bounded 2 (by decide)
  obtain ⟨M₄,m₄,k₄⟩ := bounded 4 le_rfl
  have both := local_physical_centered_weak_forms φ realφ p epoch x₀ r L σ a b (M₀+M₂+M₄) A ab short (by linarith)
    lp hs sq pos sn ratio K Kt cK cKt kdx kdt walls faces (fun t ht x hx =>
      ⟨test t ht x hx,by linarith only [(le_abs_self _).trans (k₀ t ht x hx),m₂,m₄],
      by linarith only [k₂ t ht x hx,m₀,m₄],by linarith only [k₄ t ht x hx,m₀,m₂]⟩) cap w err p₀
  apply local_centered_gibbs_test_expansion μ τ p₀ tp (fun z => w z) χ χt χx E ψt ψx St Sx
  · refine (integral_congr_ae ?_).trans both.1
    filter_upwards [jac] with z hz
    rw [hz.1,hz.2]
  · apply both.2.trans_eq (integral_congr_ae ?_)
    filter_upwards [jac] with z hz
    rw [hz.1,hz.2]
end KS.Stability
