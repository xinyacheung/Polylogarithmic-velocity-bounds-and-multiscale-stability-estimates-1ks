import KS.Stability.Ritz.ModeLedgerFrozenMacroInputs
import KS.Stability.Reverse.JointExponentialTailMoments

open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability

/-- All frozen waves in the verified spectral package obey the same first moment
and tail bounds in the actual phase minimization theorem. -/
theorem separated_scale_receiver_frozen_clock_data :
    ∃ P : ℝ,0≤P ∧ ∀ {Φ Ct} (F : RitzModeLedger.FrozenReference Φ Ct),
    Integrable (deriv Φ) ∧ Integrable (fun x=>|x| * |deriv Φ x|) ∧
    (∫ x,|x| * |deriv Φ x|)≤P ∧ Tendsto Φ atBot (𝓝 1) ∧ Tendsto Φ atTop (𝓝 (-1)) ∧
    ∀ L : ℝ,0<L → (∫ x in {x : ℝ | L< |x|},|deriv Φ x|)≤P/L := by
  let e:=fun x : ℝ=>Real.exp (-(1/3:ℝ)*|x|)
  obtain ⟨_,_,h0⟩:=reverse_joint_exponential_tail_moments (by norm_num : (0:ℝ)<1/3) 0
  obtain ⟨_,_,h1⟩:=reverse_joint_exponential_tail_moments (by norm_num : (0:ℝ)<1/3) 1
  have int0 : Integrable e:=by simpa [e] using (h0 0).1
  have int1 : Integrable (fun x : ℝ=>|x| * e x):=by simpa [e] using (h1 0).1
  let P:=∫ x,100*(|x| * e x)
  have ep (x:ℝ) : 0≤e x:=(Real.exp_pos _).le
  refine ⟨P,integral_nonneg (fun x=>by dsimp only;positivity),?_⟩
  intro Φ Ct F
  have bd (x:ℝ): |deriv Φ x|≤100*e x:=by simpa [e] using F.jets x 1 (by decide) (by decide)
  have bd1 (x:ℝ): |x| * |deriv Φ x|≤100*(|x| * e x):=by
    calc _ ≤ |x| * (100*e x):=mul_le_mul_of_nonneg_left (bd x) (abs_nonneg x)
         _ = _ := by ring
  have di:Integrable (deriv Φ):=(int0.const_mul 100).mono' (measurable_deriv _).aestronglyMeasurable (Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using bd x))
  have mi:Integrable (fun x=>|x| * |deriv Φ x|):=(int1.const_mul 100).mono' (by fun_prop) (Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs,abs_mul,abs_abs] using bd1 x))
  have mom : (∫ x,|x| * |deriv Φ x|)≤P:=integral_mono mi (int1.const_mul 100) bd1
  have ex:Tendsto (fun x:ℝ=>6*Real.exp (-(1/3:ℝ)*x)) atTop (𝓝 0):=by
    have H:=Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by norm_num : -(1/3:ℝ)<0)).2 (show Tendsto id (atTop : Filter ℝ) atTop from tendsto_id))
    simpa using H.const_mul (6:ℝ)
  have top:Tendsto Φ atTop (𝓝 (-1)):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ ex
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simpa [Real.norm_eq_abs] using (F.far x hx).1
  have bot:Tendsto Φ atBot (𝓝 1):=by
    have H:=top.comp tendsto_neg_atBot_atTop
    simpa only [Function.comp_def,F.odd,neg_neg] using H.neg
  refine ⟨di,mi,mom,bot,top,?_⟩
  intro L lp
  let S:={x : ℝ | L< |x|}
  have meas : MeasurableSet S:=measurableSet_lt measurable_const continuous_abs.measurable
  have A:=setIntegral_mono_on (s:=S) ((di.abs.const_mul L).integrableOn) mi.integrableOn meas
    (fun x hx=>mul_le_mul_of_nonneg_right (le_of_lt (show L< |x| from hx)) (abs_nonneg (deriv Φ x)))
  rw [le_div_iff₀ lp,mul_comm,←integral_const_mul]
  exact A.trans ((setIntegral_le_integral mi (Eventually.of_forall (fun _=>mul_nonneg (abs_nonneg _) (abs_nonneg _)))).trans mom)

end KS.Stability




