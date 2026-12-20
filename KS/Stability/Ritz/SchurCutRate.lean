import KS.Stability.Ritz.FiniteTailPhysical
import KS.Stability.Ritz.ActualHighModes
import KS.Stability.Estimates.ShellTimeCauchy
open Set MeasureTheory Filter Metric
namespace KS.Stability.RitzGram
open RitzFiniteFields

private theorem pair_norm {μ : Measure ℝ} {a b : ℝ→ℝ} (am : MemLp a 2 μ) (bm : MemLp b 2 μ) :
    |∫ s,a s*b s ∂μ|≤Real.sqrt (∫ s,(a s)^2 ∂μ)*Real.sqrt (∫ s,(b s)^2 ∂μ):=by
  have H:=shell_time_cauchy μ (fun s=>a s*b s) (fun s=>|a s|) (fun s=>|b s|) 1 zero_le_one
    (memLp_one_iff_integrable.mp (am.fun_mul (r:=1) bm)) am.norm bm.norm
    (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun _=>abs_nonneg _)
    (Eventually.of_forall fun _=>by simp [abs_mul])
  simpa only [one_mul,sq_abs] using H


theorem schur_cut_rate (V D g:ℝ→ℝ) (odd:Bool) (gm:Measurable g) (gi:MemLp g 2 ritzHalfMeasure)
    (vc:Continuous V) (dc:Continuous D)
    (mom:∀ j:ℕ, IntegrableOn (fun s:ℝ=>s^j*V s) (Ioi 0) ∧ IntegrableOn (fun s:ℝ=>s^j*D s) (Ioi 0))
    (fc:2*((∫ x in Ioi (32:ℝ),|V x| *(x^3/3))+(∫ x in Ioi (32:ℝ),|D x| *x))≤0.0028) :
    let b:=shockRitzFreeRow V D odd
    let c:=shockRitzFreeScalar V D odd
    let cut:=(Iic (32:ℝ)).indicator g
    MemLp b 2 ritzHalfMeasure → (∫ s,(b s)^2 ∂ritzHalfMeasure)≤0.302 →
    Real.sqrt (∫ x in Ioi (32:ℝ),(b x)^2)≤0.00004 → 0.39≤c →
    |schurValue V D g odd-schurValue V D cut odd|≤0.003*(∫ s,(g s)^2 ∂ritzHalfMeasure) := by
  intro b c cut bm B tail cpos
  let μ:=ritzHalfMeasure
  let E:=∫ s,(g s)^2 ∂μ
  have ep0:0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  have cut2:MemLp cut 2 μ:=gi.indicator measurableSet_Iic.nullMeasurableSet
  have cutE:(∫ s,(cut s)^2 ∂μ)≤E:=by
    apply integral_mono cut2.integrable_sq gi.integrable_sq
    intro s;by_cases m:s≤32 <;> simp [cut,m,sq_nonneg]
  have v3:IntegrableOn (fun s=>|V s| *(s^3/3)) (Ioi 0) volume:=by
    apply ((mom 3).1.norm.div_const 3).congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s h
    simp [Real.norm_eq_abs,abs_of_pos (show 0<s from h)];ring
  have d1:IntegrableOn (fun s=>|D s| *s) (Ioi 0) volume:=by
    apply (mom 1).2.norm.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s h
    simp [Real.norm_eq_abs,abs_of_pos (show 0<s from h),mul_comm]
  have F:= shock_ritz_finite_tail_physical V D g (L:=32) (by norm_num) vc.measurable dc.measurable gm gi v3 d1
  have bn:Real.sqrt (∫ s,(b s)^2 ∂μ)≤0.55:=by
    apply (Real.sqrt_le_iff).mpr;constructor
    · norm_num
    · exact B.trans (by norm_num)
  have ref:|∫ s,b s*cut s ∂μ|≤0.55*Real.sqrt E:=(pair_norm bm cut2).trans
    (mul_le_mul bn (Real.sqrt_le_sqrt cutE) (Real.sqrt_nonneg _) (by norm_num))
  let μt:=volume.restrict (Ioi (32:ℝ))
  have eqμ:μ.restrict (Ioi (32:ℝ))=μt:=by
    dsimp only [μ,μt,ritzHalfMeasure];rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr]
    exact Ioi_subset_Ioi (by norm_num)
  have leμ:μt≤μ:=eqμ ▸ Measure.restrict_le_self
  have diff: (∫ s,b s*g s ∂μ)-(∫ s,b s*cut s ∂μ)=∫ s,b s*g s ∂μt:=by
    rw [←integral_sub (memLp_one_iff_integrable.mp (bm.fun_mul (r:=1) gi)) (memLp_one_iff_integrable.mp (bm.fun_mul (r:=1) cut2)),←eqμ,←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae;filter_upwards with s
    by_cases h:s≤32
    · simp [cut,h,not_lt_of_ge h]
    · simp [cut,h,lt_of_not_ge h]
  have tailE:(∫ s,(g s)^2 ∂μt)≤E:=integral_mono_measure leμ (Eventually.of_forall fun _=>sq_nonneg _) gi.integrable_sq
  have diffcap:|(∫ s,b s*g s ∂μ)-(∫ s,b s*cut s ∂μ)|≤0.00004*Real.sqrt E:=by
    rw [diff]
    exact (pair_norm (bm.mono_measure leμ) (gi.mono_measure leμ)).trans
      (mul_le_mul tail (Real.sqrt_le_sqrt tailE) (Real.sqrt_nonneg _) (by norm_num))
  have G:=shock_ritz_rank_perturbation (c:=c) (d:=c) (ec:=0) (by norm_num : (0:ℝ)<0.39) cpos
    (by linarith) (by norm_num) (by norm_num) le_rfl (Real.sqrt_nonneg _) diffcap ref (by simp)
  simp only [mul_zero,zero_div,add_zero,Real.sq_sqrt ep0] at G
  have sch : ∀ a b t u:ℝ,|(a-t)-(b-u)|≤|a-b|+|t-u|:=by
    intro a b t u;rw [show (a-t)-(b-u)=(a-b)+(-(t-u)) by ring];simpa only [abs_neg] using abs_add_le (a-b) (-(t-u))
  refine (sch _ _ _ _).trans ((add_le_add (F.trans (mul_le_mul_of_nonneg_right fc ep0)) G).trans ?_)
  dsimp only [E,μ];rw [←add_mul];apply mul_le_mul_of_nonneg_right _ ep0;norm_num


end KS.Stability.RitzGram
