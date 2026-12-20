import KS.Stability.Localization.ActualLimitLowerContact
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace KS.Stability
/-- The enlarged receiver physics supplies its exact fourth translation
budget on the whole half core, uniformly for the original failure sequence. -/
def KSActualLimitLowerContactWithShifts : Prop :=
  ∀ (φ : ℕ→H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L σ : ℕ→ℝ) (M : ℝ),0≤M →
    (∀ n,0<L n) → (∀ n,0<σ n) → (∀ n,((L n)^3)⁻¹=(σ n)^2) →
    Tendsto σ atTop (𝓝 0) → Tendsto (fun n => ((r n)^2/L n)/σ n) atTop (𝓝 0) →
    (∀ n t,t∈Icc (-1:ℝ) 0 → 0<epoch n+(r n)^4*(L n*t)) →
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let H := fun n => finiteProtectedHLSlowHeight (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let μ := (volume.restrict (Ioc (-1:ℝ) 0)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    let Z := Icc (-1:ℝ) 0 × Icc (-(1/2):ℝ) (1/2)
    (∀ n t,t∈Icc (-1:ℝ) 0 → (∫ x in (-1:ℝ)..1,(U n t x)^2)≤1) →
    (∀ n,(∫ t in (-1:ℝ)..0,∫ x in (-1:ℝ)..1,(U n t x)^2+((L n)^3)⁻¹*(iteratedDeriv 2 (U n t) x)^2)≤M) →
    (∃ Mshift : ℝ,0≤Mshift ∧ ∀ n : ℕ,∀ h∈Icc (0:ℝ) (1/8),
      (∫ t in (-1:ℝ)..0,∫ x in (-(1/2):ℝ)..1/2,(U n t (x+h)-U n t x)^4)≤Mshift*Real.sqrt h) →
    ∀ (F : Z →ᵇ ℝ) (w : Lp ℝ 4 μ),
    TendstoUniformly (fun n (z:Z) => H n z.1.val z.2.val-H n (-1) 0) F atTop →
    Tendsto (fun n => ∫ z,(U n z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) →
    KSQuadraticLowerContact (fun z => F (projIcc (-1) 0 (by norm_num) z.1,projIcc (-(1/2):ℝ) (1/2) (by norm_num) z.2))
end KS.Stability
