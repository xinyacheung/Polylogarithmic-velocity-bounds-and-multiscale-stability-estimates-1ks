import KS.Stability.Ritz.KernelAbsolute
import KS.Stability.Ritz.HalflineKernelData
open Set MeasureTheory Filter
namespace KS.Stability
/-- A Volterra row on a curvature supported after L only samples
coefficient moments after the same L. The weight supplied below bounds
the actual absolute row before the two integrals are exchanged. -/
theorem shock_ritz_tail_functional (A W g : ℝ→ℝ) (K:ℝ→ℝ→ℝ) {L n:ℝ} (lp:0≤L) (_np:0≤n)
    (am:Measurable A) (km:Measurable (fun z:ℝ×ℝ=>K z.1 z.2*g z.2))
    (ki:∀ᵐ x ∂ritzHalfMeasure, Integrable (fun s=>K x s*g s) ritzHalfMeasure)
    (moment:IntegrableOn W (Ioi 0))
    (cap:∀ x>0,|A x| *(∫ s,|K x s*g s| ∂ritzHalfMeasure)≤W x*n)
    (off:∀ s≤L,g s=0) (volterra:∀ x s,x<s → K x s=0) :
    let μ:=ritzHalfMeasure
    Integrable (fun s=>(∫ x,A x*K x s ∂μ)*g s) μ ∧
    |∫ s,(∫ x,A x*K x s ∂μ)*g s ∂μ|≤(∫ x in Ioi L,W x)*n:=by
  intro μ
  have good : ∀ᵐ x ∂μ,0<x:=ae_restrict_mem measurableSet_Ioi
  let R:=fun x=>∫ s,K x s*g s ∂μ
  let Rabs:=fun x=>∫ s,|K x s*g s| ∂μ
  have rm : Measurable Rabs:=(continuous_abs.measurable.comp km).stronglyMeasurable.integral_prod_right'.measurable
  have rp (x:ℝ) : 0≤Rabs x:=integral_nonneg (fun _=>abs_nonneg _)
  have pay : Integrable (fun x=>|A x| *Rabs x) μ:=by
    apply (moment.mul_const n).mono' ((continuous_abs.measurable.comp am).mul rm).aestronglyMeasurable
    filter_upwards [good] with x hx
    change ‖|A x| *Rabs x‖≤_;rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (rp x))];exact cap x hx
  have pair:=shock_ritz_rank_absolute μ A (fun x s=>K x s*g s) am km ki pay
  refine ⟨pair.integral_prod_right.congr (Eventually.of_forall (fun s=>by simp only [←mul_assoc,integral_mul_const])),?_⟩
  rw [←shock_ritz_rank_fubini μ A K g pair]
  have zeroR (x:ℝ) (hx:x≤L) : R x=0:=by
    apply integral_eq_zero_of_ae;filter_upwards with s
    change K x s*g s=0
    by_cases h:s≤L
    · rw [off s h,mul_zero]
    · rw [volterra x s (lt_of_le_of_lt hx (lt_of_not_ge h)),zero_mul]
  change |∫ x,A x*R x ∂μ|≤_
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi L) (fun x hx=>by rw [zeroR x (le_of_not_gt hx),mul_zero])]
  calc
    _ ≤ ∫ x in Ioi L,|A x*R x| ∂μ:=abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioi L,|A x| *Rabs x ∂μ:=by
      have ai : Integrable (fun x=>A x*R x) μ:=pair.integral_prod_left.congr (Eventually.of_forall (fun x=>by change (∫ y,A x*(K x y*g y) ∂μ)=A x*R x;rw [integral_const_mul]))
      apply setIntegral_mono_on ai.abs.integrableOn pay.integrableOn measurableSet_Ioi
      intro x _;rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs (μ:=μ) (f:=fun s=>K x s*g s)) (abs_nonneg _)
    _ ≤ ∫ x in Ioi L,W x*n ∂μ:=by
      apply setIntegral_mono_on pay.integrableOn (moment.mul_const n).integrableOn measurableSet_Ioi
      intro x hx;exact cap x (lp.trans_lt hx)
    _ = _:=by dsimp only [μ,ritzHalfMeasure];rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi lp),integral_mul_const]
end KS.Stability
