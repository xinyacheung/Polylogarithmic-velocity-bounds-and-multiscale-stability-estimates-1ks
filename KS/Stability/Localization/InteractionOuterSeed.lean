import KS.Stability.Localization.DissipationCore
open Set MeasureTheory
namespace KS.Stability
/-- Outer polynomial energy paid by the old order-zero/order-two caps.
The actual time length and interval width are displayed explicitly. -/
theorem local_interaction_outer_seed (u v : ℝ→ℝ→ℝ) {a b c B A : ℝ} (ab : a≤b) (bp : 0<B) (ap : 0≤A)
    (cu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc (c-B) (c+B)))
    (cv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ Icc (c-B) (c+B)))
    (cap : ∀ t∈Icc a b,∀ x∈Icc (c-B) (c+B),|u t x|≤A ∧ |v t x|≤A)
    (mass : ∀ t∈Icc a b,(∫ x in c-B..c+B,(u t x)^2)≤1) :
    (∫ t in a..b,∫ x in c-B..c+B,(v t x)^2)≤(b-a)*(2*B*A^2) ∧
    B⁻¹*(∫ t in a..b,∫ x in c-B..c+B,|u t x|^3)≤B⁻¹*((b-a)*A) := by
  let X := Icc (c-B) (c+B)
  let box := Icc a b ×ˢ X
  have lh : c-B≤c+B := by linarith only [bp]
  have jointV : ContinuousOn (Function.uncurry (fun t x => (v t x)^2)) box := by
    apply (cv.pow 2).congr; intro _ _; rfl
  have jointK : ContinuousOn (Function.uncurry (fun t x => |u t x|^3)) box := by
    apply (cu.abs.pow 3).congr; intro _ _; rfl
  have dv := local_box_time_integrable ab lh _ jointV
  have ik := local_box_time_integrable ab lh _ jointK
  have slice (t : ℝ) (ht : t∈Icc a b) : ContinuousOn (u t) X ∧ ContinuousOn (v t) X := by
    have H : MapsTo (fun x : ℝ => (t,x)) X box := fun x hx => ⟨ht,hx⟩
    exact ⟨cu.comp (continuous_const.prodMk continuous_id).continuousOn H,cv.comp (continuous_const.prodMk continuous_id).continuousOn H⟩
  have dcap (t : ℝ) (ht : t∈Icc a b) : (∫ x in c-B..c+B,(v t x)^2)≤2*B*A^2 := by
    have test (x : ℝ) (hx : x∈X) : (v t x)^2≤A^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cap t ht x hx).2 2
    have H := intervalIntegral.integral_mono_on (μ:=volume) lh (((slice t ht).2.pow 2).intervalIntegrable_of_Icc lh)
      (intervalIntegrable_const (c:=A^2)) test
    rw [intervalIntegral.integral_const,smul_eq_mul] at H
    exact H.trans_eq (by ring)
  have kcap (t : ℝ) (ht : t∈Icc a b) : (∫ x in c-B..c+B,|u t x|^3)≤A := by
    have u' := (slice t ht).1
    have test (x : ℝ) (hx : x∈X) : |u t x|^3≤A*(u t x)^2 := by
      rw [pow_succ,sq_abs,mul_comm (u t x ^ 2)]
      exact mul_le_mul_of_nonneg_right (cap t ht x hx).1 (sq_nonneg _)
    have H := intervalIntegral.integral_mono_on (μ:=volume) lh ((u'.abs.pow 3).intervalIntegrable_of_Icc lh)
      ((u'.pow 2).intervalIntegrable_of_Icc lh |>.const_mul A) test
    change (∫ x in c-B..c+B,|u t x|^3)≤∫ x in c-B..c+B,A*(u t x)^2 at H
    rw [intervalIntegral.integral_const_mul] at H
    exact H.trans ((mul_le_mul_of_nonneg_left (mass t ht) ap).trans_eq (mul_one _))
  have D := intervalIntegral.integral_mono_on (μ:=volume) ab dv (intervalIntegrable_const (c:=2*B*A^2)) dcap
  have K := intervalIntegral.integral_mono_on (μ:=volume) ab ik (intervalIntegrable_const (c:=A)) kcap
  rw [intervalIntegral.integral_const,smul_eq_mul] at D K
  exact ⟨D,mul_le_mul_of_nonneg_left K (inv_nonneg.mpr bp.le)⟩
end KS.Stability