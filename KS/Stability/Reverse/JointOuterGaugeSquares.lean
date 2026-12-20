import KS.Stability.Reverse.JointReferenceAllSquares
import KS.Stability.Reverse.JointOuterSquareBudget
import KS.Stability.Reverse.JointClampedGradientPrice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Global square reserve for the very same clamped reference test, keeping the
free core price intact while the two shoulders spend weak mass and curvature. -/
theorem reverse_joint_outer_gauge_squares (b F : ℝ → ℝ)
    {l x₁ x₂ u B₄ B₂ ε : ℝ} (l₁ : l≤x₁) (x₁₂ : x₁≤x₂) (r₂ : x₂≤u) (b₄ : 0≤B₄) (b₂ : 0≤B₂) (ep : 0<ε)
    (cb : ContDiff ℝ 2 b) (cf : ContDiff ℝ 1 F) (dd : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv F) x)
    (hw : ∀ x,(Real.exp (-b x))^2≤1) (af : AbsolutelyContinuousOnInterval (deriv F) l u)
    (iq : ∀ p q,IntervalIntegrable (fun x => (deriv (deriv F) x)^2) volume p q)
    (mix : IntervalIntegrable (fun x => F x*deriv (deriv F) x) volume l u) (fl : F l=0) (fu : F u=0) :
    let a := deriv b
    let Y := fun x => Real.exp (-b x)*F x
    let S := fun x => (deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(deriv (deriv Y) x)^2
    let U := fun x => 146*(a x)^4+36*(deriv a x)^2
    let V := fun x => 72*(a x)^2
    (∀ x,x∈Icc l x₁ ∨ x∈Icc x₂ u → U x≤B₄ ∧ V x≤B₂) →
    (∫ x in l..u,S x)-(∫ x in x₁..x₂,S x)≤
      (6+ε)*(∫ x in l..u,(deriv (deriv F) x)^2)+(B₄+(B₂/2)^2/ε)*(∫ x in l..u,(F x)^2) := by
  intro a Y S U V weak
  have ca := cb.differentiable_deriv_two.continuous
  have da : Continuous (deriv a) := cb.deriv'.continuous_deriv_one
  have cu : Continuous U := (continuous_const.mul (ca.pow 4)).add (continuous_const.mul (da.pow 2))
  have cv : Continuous V := continuous_const.mul (ca.pow 2)
  have ci : Continuous (fun x => U x*(F x)^2+V x*(deriv F x)^2) :=
    (cu.mul (cf.continuous.pow 2)).add (cv.mul (cf.continuous_deriv_one.pow 2))
  have maj := reverse_joint_reference_all_squares b F cb (cf.differentiable (by decide)) dd hw
  have my : Measurable Y := ((Real.continuous_exp.comp cb.continuous.neg).mul cf.continuous).measurable
  have ms : Measurable S :=
    ((((measurable_deriv _).add ((ca.measurable.pow_const 2).mul my)).pow_const 2).add
      (((measurable_const.mul ca.measurable).mul (measurable_deriv _) |>.add (da.measurable.mul my)).pow_const 2)).add ((measurable_deriv _).pow_const 2)
  have iS (p q : ℝ) : IntervalIntegrable S volume p q :=
    (((iq p q).const_mul 6).add (ci.intervalIntegrable p q)).mono_fun' ms.aestronglyMeasurable (by
      filter_upwards [ae_restrict_of_ae (s:=uIoc p q) maj] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤S x by dsimp only [S]; positivity)]
      exact hx)
  have cap : ∀ᵐ x ∂volume,x∈Icc l x₁ ∨ x∈Icc x₂ u →
      S x≤6*(deriv (deriv F) x)^2+B₄*(F x)^2+B₂*(deriv F x)^2 := by
    filter_upwards [maj] with x hx h
    obtain ⟨uv,vv⟩ := weak x h
    change S x≤6*(deriv (deriv F) x)^2+(U x*(F x)^2+V x*(deriv F x)^2) at hx
    linarith only [hx,mul_le_mul_of_nonneg_right uv (sq_nonneg (F x)),mul_le_mul_of_nonneg_right vv (sq_nonneg (deriv F x))]
  have out := reverse_joint_outer_square_budget S (fun x => (deriv (deriv F) x)^2) (fun x => (deriv F x)^2)
    (fun x => (F x)^2) l₁ x₁₂ r₂ b₄ b₂ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    iS iq (fun p q => (cf.continuous_deriv_one.pow 2).intervalIntegrable p q) (fun p q => (cf.continuous.pow 2).intervalIntegrable p q) cap
  have grad := reverse_joint_clamped_gradient_price F ((l₁.trans x₁₂).trans r₂) b₂ ep cf af (iq l u) mix fl fu
  linarith only [out,grad]
end KS.Stability
