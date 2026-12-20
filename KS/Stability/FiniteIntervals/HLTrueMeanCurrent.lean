import KS.Stability.FiniteIntervals.HLGibbsMeanEquations
import KS.Stability.FiniteIntervals.HLJointSlowJet
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Jointly continuous currents directly supply the rectangle and both
slice integrals and recover the same product-measure formulation. -/
theorem finite_HL_rectangle_integrals {a b l h : ℝ} (ab : a≤b) (lh : l≤h) (f : ℝ → ℝ → ℝ)
    (cf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc l h)) :
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    Integrable (Function.uncurry f) μ ∧
    (∀ x∈Icc l h, IntervalIntegrable (fun t => f t x) volume a b) ∧
    (∀ t∈Icc a b, IntervalIntegrable (f t) volume l h) ∧
    (∫ z, f z.1 z.2 ∂μ)=∫ t in a..b,∫ x in l..h,f t x := by
  intro μ
  have H : Integrable (Function.uncurry f) μ := by
    dsimp only [μ]; rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    exact (cf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine ⟨H,?_,?_,?_⟩
  · intro x hx
    exact (cf.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun z hz => ⟨hz,hx⟩)).intervalIntegrable_of_Icc ab
  · intro t ht
    exact (cf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨ht,hz⟩)).intervalIntegrable_of_Icc lh
  · simp only [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le lh]
    exact integral_prod _ H

theorem finite_HL_true_mean_current (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp a b l h : ℝ} (hL : 0<L) (ab : a≤b) (lh : l≤h)
    (htime : ∀ t∈Icc a b,0<epoch+r^4*(L*t))
    (ψ χ ψt ψx χt χx : ℝ → ℝ → ℝ) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let W := finiteProtectedHLGibbsWeight ψ F χ temp
    let e := fun t x => -(L^3)⁻¹*iteratedDeriv 3 (U t) x-(r^2/L)*deriv (U t) x
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    let X := fun t x => W t x*(ψx t x-U t x)/temp+Real.exp ((ψ t x-F t x)/temp)*χx t x
    let T := fun t x => W t x*(ψt t x+(U t x)^2/2-e t x)/temp+Real.exp ((ψ t x-F t x)/temp)*χt t x
    (∀ t∈Icc a b,∀ x∈Icc l h,
      HasDerivAt (fun v => ψ v x) (ψt t x) t ∧ HasDerivAt (ψ t) (ψx t x) x ∧
      HasDerivAt (fun v => χ v x) (χt t x) t ∧ HasDerivAt (χ t) (χx t x) x) →
    (∀ x∈Icc l h,χ a x=0 ∧ χ b x=0) → (∀ t∈Icc a b,χ t l=0 ∧ χ t h=0) →
    (∀ g∈[ψ,χ,ψt,ψx,χt,χx,F],ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc l h)) →
    (∫ z,T z.1 z.2 ∂μ)=0 ∧ (∫ z,X z.1 z.2 ∂μ)=0 := by
  intro F U W e μ X T jets bt bx cont
  have cψ := cont ψ (by simp)
  have cχ := cont χ (by simp)
  have cF := cont F (by simp)
  have A := Real.continuous_exp.comp_continuousOn ((cψ.sub cF).div_const temp)
  have cW := A.mul cχ
  have H (k) (hk : k≤4) := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=l) (h:=h) htime k hk
  have cU := H 0 (by decide)
  have c₁ := H 1 (by decide)
  simp only [iteratedDeriv_zero] at cU
  simp only [iteratedDeriv_one] at c₁
  have ce := ((continuousOn_const (c:= -(L^3)⁻¹)).mul (H 3 (by decide))).sub
    ((continuousOn_const (c:=r^2/L)).mul c₁)
  have CX : ContinuousOn (Function.uncurry X) _ :=
    ((cW.mul ((cont ψx (by simp)).sub cU)).div_const temp).add (A.mul (cont χx (by simp)))
  have CT : ContinuousOn (Function.uncurry T) _ :=
    ((cW.mul (((cont ψt (by simp)).add ((cU.pow 2).div_const 2)).sub ce)).div_const temp).add
      (A.mul (cont χt (by simp)))
  obtain ⟨tx,t₁,_,t₂⟩ := finite_HL_rectangle_integrals ab lh T CT
  obtain ⟨_,_,x₁,x₂⟩ := finite_HL_rectangle_integrals ab lh X CX
  rw [t₂,x₂]
  exact finite_HL_gibbs_mean_equations φ hφ hL ab lh htime ψ χ ψt ψx χt χx jets bt bx tx t₁ x₁
end KS.Stability
