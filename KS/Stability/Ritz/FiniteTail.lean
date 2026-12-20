import KS.Stability.Ritz.SharpPrimitive
open Set MeasureTheory Filter
namespace KS.Stability
/-- Removing the unsupported input coordinates changes a signed lower
coefficient by at most twice its true tail moment. -/
theorem shock_ritz_actual_tail_component (μ : Measure ℝ) (A P Q W : ℝ→ℝ) (L E : ℝ)
    (pm : AEStronglyMeasurable P μ) (qm : AEStronglyMeasurable Q μ) (am : Measurable A)
    (_wp : ∀ᵐ x ∂μ,0≤W x) (_ep : 0≤E) (major : Integrable (fun x=>|A x| *W x) μ)
    (p : ∀ᵐ x ∂μ,(P x)^2≤W x*E) (q : ∀ᵐ x ∂μ,(Q x)^2≤W x*E)
    (same : ∀ x≤L,P x=Q x) :
    |(∫ x,A x*(P x)^2 ∂μ)-(∫ x,A x*(Q x)^2 ∂μ)|≤2*(∫ x in Ioi L,|A x| *W x ∂μ)*E:=by
  have int (F : ℝ→ℝ) (fm : AEStronglyMeasurable F μ) (h : ∀ᵐ x ∂μ,(F x)^2≤W x*E) :
      Integrable (fun x=>A x*(F x)^2) μ:=by
    apply (major.mul_const E).mono' (am.aestronglyMeasurable.mul (fm.pow 2))
    filter_upwards [h] with x hx
    change ‖A x*(F x)^2‖≤(|A x| *W x)*E
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (F x)),mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have ip:=int P pm p
  have iq:=int Q qm q
  let B:=fun x=>A x*(P x)^2-A x*(Q x)^2
  have ib : Integrable B μ:=ip.sub iq
  have supp : Function.support B⊆Ioi L:=by
    intro x h
    by_contra z
    have eq:=same x (le_of_not_gt z)
    exact h (by dsimp only [B];rw [eq,sub_self])
  rw [←integral_sub ip iq]
  change |∫ x,B x ∂μ|≤_
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi L) (fun x hx=>Function.notMem_support.mp (fun h=>hx (supp h)))]
  have dom : ∀ᵐ x ∂μ.restrict (Ioi L),|B x|≤2*(|A x| *W x)*E:=by
    filter_upwards [ae_restrict_of_ae p,ae_restrict_of_ae q] with x hp hq
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (P x)),abs_of_nonneg (sq_nonneg (Q x))]
    nlinarith only [mul_le_mul_of_nonneg_left hp (abs_nonneg (A x)),mul_le_mul_of_nonneg_left hq (abs_nonneg (A x))]
  calc
    _ ≤ ∫ x in Ioi L,|B x| ∂μ:=abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioi L,2*(|A x| *W x)*E ∂μ:=integral_mono_ae ib.integrableOn.abs ((major.integrableOn.const_mul 2).mul_const E) dom
    _ = _ :=by rw [integral_mul_const,integral_const_mul]
end KS.Stability
