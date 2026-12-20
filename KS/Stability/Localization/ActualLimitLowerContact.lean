import KS.Stability.Localization.TerminalFromQuadraticContact
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace KS.Stability
/-- Lower viscosity test used at the physical terminal comparison. -/
def KSQuadraticLowerContact (G : ℝ×ℝ→ℝ) : Prop :=
  ∀ t∈Icc (-1/4:ℝ) 0,∀ x∈Icc (-1/8:ℝ) (1/8),∀ T<t,∀ ε>0,∀ z∈Ioo (-3/4:ℝ) T ×ˢ Ioo (-1/4:ℝ) (1/4),∀ K : ℝ,
      let ψ := fun a b : ℝ => K-((b-x)^2/2+ε)/(t-a)
      (∀ w∈Icc (-3/4:ℝ) T ×ˢ Icc (-1/4:ℝ) (1/4),ψ w.1 w.2≤G w) → ψ z.1 z.2=G z →
      ∀ V P : ℝ,HasDerivAt (fun a => ψ a z.2) V z.1 → HasDerivAt (ψ z.1) P z.2 → 0≤V+P^2/2
/-- The outstanding contact implication, quantified on actual solutions with
their exact vanishing coefficients, true bulk dissipation and joint limits. -/
def KSActualLimitLowerContact : Prop :=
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
    ∀ (F : Z →ᵇ ℝ) (w : Lp ℝ 4 μ),
    TendstoUniformly (fun n (z:Z) => H n z.1.val z.2.val-H n (-1) 0) F atTop →
    Tendsto (fun n => ∫ z,(U n z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) →
    KSQuadraticLowerContact (fun z => F (projIcc (-1) 0 (by norm_num) z.1,projIcc (-(1/2):ℝ) (1/2) (by norm_num) z.2))
end KS.Stability
