import KS.Stability.Ritz.TailFunctional
import KS.Stability.Ritz.RankTailRows
import KS.Stability.Ritz.FreeTraceCoefficients
open Set MeasureTheory Filter
namespace KS.Stability
/-- The rank row on curvature supported after the retained mesh costs
exactly the coefficient-tail weight used for its continuum Schur update. -/
theorem shock_ritz_physical_rank_tail (V D g:ℝ→ℝ) (odd:Bool) {L:ℝ} (lp:0≤L)
    (vm:Measurable V) (dm:Measurable D) (gm:Measurable g) (gi:MemLp g 2 ritzHalfMeasure)
    (loc:∀ x≥0,IntervalIntegrable g volume 0 x) (off:∀ s≤L,g s=0)
    (v:IntegrableOn (fun x=>|V x| *(1+x^3)) (Ioi 0))
    (d:IntegrableOn (fun x=>|D x| *(1+x)) (Ioi 0)) :
    let μ:=ritzHalfMeasure
    let j:ℕ:=if odd then 1 else 0
    let b:=fun t=>(∫ x in Ici t,V x*x^j*(x-t))+(if odd then ∫ x in Ici t,D x else 0)
    let n:=Real.sqrt (∫ s,(g s)^2 ∂μ)
    Integrable (fun s=>b s*g s) μ ∧
    |∫ s,b s*g s ∂μ|≤((∫ x in Ioi L,|V x| *(1+x^3))+(if odd then ∫ x in Ioi L,|D x| *(1+x) else 0))*n:=by
  intro μ j b n
  let k:ℝ:=if odd then 1 else 0
  have kp : 0≤k:=by cases odd <;> norm_num [k]
  let ga:=fun s=>|g s|
  have gai : MemLp ga 2 μ:=gi.norm
  have N : Real.sqrt (∫ s,(ga s)^2 ∂μ)=n:=by simp [ga,n]
  have K0 (x s:ℝ) : 0≤ritzRamp x s ∧ 0≤ritzStep x s:=by
    by_cases h:s∈Ioc (0:ℝ) x
    · simp [ritzRamp,ritzStep,h,sub_nonneg.mpr h.2]
    · simp [ritzRamp,ritzStep,h]
  have rv (x:ℝ) : (∫ s,|ritzRamp x s*g s| ∂μ)=∫ s,ritzRamp x s*ga s ∂μ:=by
    apply integral_congr_ae;filter_upwards with s;simp only [ga,abs_mul,abs_of_nonneg (K0 x s).1]
  have rd (x:ℝ) : (∫ s,|ritzStep x s*g s| ∂μ)=∫ s,ritzStep x s*ga s ∂μ:=by
    apply integral_congr_ae;filter_upwards with s;simp only [ga,abs_mul,abs_of_nonneg (K0 x s).2]
  obtain ⟨⟨mr,ir⟩,⟨ms,is⟩⟩:=shock_ritz_halfline_kernel_data g gm loc
  have vr:=shock_ritz_tail_functional (fun x=>V x*x^j) (fun x=>|V x| *(1+x^3)) g ritzRamp lp
    (Real.sqrt_nonneg _) (vm.mul (measurable_id.pow_const j)) mr ir v (n:=n) (by
      intro x hx
      have H:=(shock_ritz_rank_tail_rows ga gai hx.le odd).1
      rw [N] at H
      rw [rv,abs_mul,abs_of_nonneg (pow_nonneg hx.le j)]
      exact (mul_assoc _ _ _).le.trans ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans H) (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm))
    off (fun x s h=>by simp [ritzRamp,show s∉Ioc (0:ℝ) x from fun m=>not_le.mpr h m.2])
  have wd : IntegrableOn (fun x=>k*(|D x| *(1+x))) (Ioi 0):= d.const_mul k
  have dr:=shock_ritz_tail_functional (fun x=>D x*k) (fun x=>k*(|D x| *(1+x))) g ritzStep lp
    (Real.sqrt_nonneg _) (dm.mul measurable_const) ms is wd (n:=n) (by
      intro x hx;have H:=(shock_ritz_rank_tail_rows ga gai hx.le odd).2
      rw [N] at H;rw [rd,abs_mul,abs_of_nonneg kp]
      have Ha:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans H) (mul_nonneg (abs_nonneg (D x)) kp)
      exact Ha.trans_eq (by ring))
    off (fun x s h=>by simp [ritzStep,show s∉Ioc (0:ℝ) x from fun m=>not_le.mpr h m.2])
  have good : ∀ᵐ s ∂μ,0<s:=ae_restrict_mem measurableSet_Ioi
  have eq : (fun s=>b s*g s)=ᵐ[μ] (fun s=>(∫ x,V x*x^j*ritzRamp x s ∂μ)*g s+(∫ x,D x*k*ritzStep x s ∂μ)*g s):=by
    filter_upwards [good] with s hs;rw [←add_mul];exact congrArg (fun u=>u*g s) (shock_ritz_free_trace_coefficients V D odd hs).1.symm
  refine ⟨(vr.1.add dr.1).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_add vr.1 dr.1]
  refine (abs_add_le _ _).trans ((add_le_add vr.2 dr.2).trans_eq ?_)
  rw [integral_const_mul]
  cases odd <;> simp [k,add_mul]
end KS.Stability