import KS.Stability.Localization.EntropyPhysicalError
import KS.Stability.Localization.MassPhysicalError
import KS.Stability.Localization.BurgersTestedFluxes
open Set MeasureTheory SchwartzMap Filter
open scoped Topology
namespace KS.Stability
/-- One compactly supported time-dependent smooth test in the actual
vanishing-regularization sequence. The two conclusions are distributional
conservation and the signed quadratic entropy inequality for the same limit. -/
theorem local_physical_burgers_limit (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L σ : ℕ → ℝ) (a b M A : ℝ) (ab : a≤b) (hM : 0≤M)
    (lp : ∀ n,0<L n) (hs : ∀ n,0<σ n) (sq : ∀ n,((L n)^3)⁻¹=(σ n)^2)
    (pos : ∀ n s,s∈Icc a b → 0<epoch n+(r n)^4*(L n*s))
    (sn : Tendsto σ atTop (𝓝 0)) (ratio : Tendsto (fun n => ((r n)^2/L n)/σ n) atTop (𝓝 0))
    (K : ℕ → ℝ → ℝ → ℝ) (Kt : ℝ → ℝ → ℝ)
    (cK : ∀ i≤4,ContinuousOn (Function.uncurry (K i)) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (cKt : ContinuousOn (Function.uncurry Kt) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (kdx : ∀ i<4,∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (K i t) (K (i+1) t y) y)
    (kdt : ∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (fun z => K 0 z y) (Kt t y) t)
    (walls : ∀ i<4,∀ t∈Icc a b,K i t (-1)=0 ∧ K i t 1=0)
    (faces : ∀ y,K 0 b y=0 ∧ K 0 a y=0)
    (test : ∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,0≤K 0 t y ∧ K 0 t y≤M ∧ |K 2 t y|≤M ∧ |K 4 t y|≤M) :
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let obs := fun (i : ℕ) (v : ℝ → ℝ → ℝ) => ∫ t in a..b,∫ y in (-1:ℝ)..1,
      K 1 t y*(v t y)^(i+1)/(i+1)+Kt t y*(v t y)^i/i
    (∀ n,(∫ t in a..b,∫ y in (-1:ℝ)..1,1+(U n t y)^2)≤A) →
    (∀ n,(∫ t in a..b,∫ y in (-1:ℝ)..1,(U n t y)^2+(σ n)^2*(iteratedDeriv 2 (U n t) y)^2)≤A) →
    ∀ w : ℝ → ℝ → ℝ,
      (∀ i : ℕ,i=1 ∨ i=2 → Tendsto (fun n => obs i (U n)) atTop (𝓝 (obs i w))) →
      obs 1 w=0 ∧ 0≤obs 2 w := by
  intro U obs mass bending w conv
  let η := fun n => (r n)^2/L n
  have ep : Tendsto η atTop (𝓝 0) := by
    have H := ratio.mul sn
    simpa only [zero_mul,div_mul_cancel₀ _ (hs _).ne'] using H
  have van : Tendsto (fun n => M*((σ n)^2+η n)*A) atTop (𝓝 0) := by
    simpa using (((sn.pow 2).add ep).const_mul M).mul_const A
  have evan : Tendsto (fun n => -(M*(2*σ n+η n/σ n+(σ n)^2)*A)) atTop (𝓝 0) := by
    simpa using (((((sn.const_mul 2).add ratio).add (sn.pow 2)).const_mul M).mul_const A).neg
  have bound (n : ℕ) : |obs 1 (U n)|≤M*((σ n)^2+η n)*A := by
    have H := local_mass_physical_error (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n) a b
      (lp n) ab (pos n) K Kt cK cKt kdx kdt walls faces M A hM
      (fun t ht y hy => (test t ht y hy).2.2) (mass n)
    simpa only [obs,Nat.cast_one,one_add_one_eq_two,pow_one,div_one,sq n] using H
  have boundE (n : ℕ) : -(M*(2*σ n+η n/σ n+(σ n)^2)*A)≤obs 2 (U n) := by
    have H := local_entropy_physical_error (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n) a b
      (lp n) ab (pos n) K Kt cK cKt kdx kdt walls faces (σ n) M A (hs n) (sq n) hM test (bending n)
    simpa only [obs,Nat.cast_ofNat,Nat.reduceAdd,show (2:ℝ)+1=3 by norm_num] using H
  have zero := le_of_tendsto_of_tendsto' (conv 1 (Or.inl rfl)).abs van bound
  exact ⟨abs_nonpos_iff.mp zero,le_of_tendsto_of_tendsto' evan (conv 2 (Or.inr rfl)) boundE⟩
end KS.Stability
