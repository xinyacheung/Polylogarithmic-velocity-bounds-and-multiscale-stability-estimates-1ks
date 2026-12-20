import KS.Stability.Ritz.CellIntegralTools
open Set MeasureTheory Filter
namespace KS.Stability
/-- The strict upper triangle is exactly X_j+(a_j-mid_i)Y_j, in the
normalized h^(-1/2) indicator basis. No midpoint rule occurs. -/
theorem shock_ritz_upper_cell_entry (T0 T1:ℝ→ℝ) (t0:Continuous T0) (t1:Continuous T1)
    {a b h:ℝ} (hp:0<h) (order:a+h≤b):
    let μ:=shockRitzCellMeasure a h
    let ν:=shockRitzCellMeasure b h
    let X:=∫ u in (0:ℝ)..h,T0 (b+u)+u*T1 (b+u)
    let Y:=∫ u in (0:ℝ)..h,T1 (b+u)
    (∫ z:ℝ×ℝ,shockRitzKernel T0 T1 z.1 z.2 ∂μ.prod ν)/h=X+(b-(a+h/2))*Y:=by
  intro μ ν X Y
  let F:=fun z:ℝ×ℝ=>T0 z.2+(z.2-z.1)*T1 z.2
  have cf : Continuous F:=by dsimp only [F];fun_prop
  have iF:Integrable F (μ.prod ν):=shock_ritz_cell_product_integrable cf
  have good : ∀ᵐ z:ℝ×ℝ ∂μ.prod ν,z.1∈Ioc a (a+h) ∧ z.2∈Ioc b (b+h):=by
    apply (Measure.ae_prod_iff_ae_ae ((measurable_fst measurableSet_Ioc).inter (measurable_snd measurableSet_Ioc))).mpr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=a+h))] with s hs
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=b) (b:=b+h))] with t ht;exact ⟨hs,ht⟩
  have eq : (fun z:ℝ×ℝ=>shockRitzKernel T0 T1 z.1 z.2)=ᵐ[μ.prod ν] F:=good.mono (fun z hz=>ite_eq_left (hz.1.2.trans (order.trans hz.2.1.le)))
  rw [integral_congr_ae eq,integral_prod_symm F iF]
  have aa : a≤a+h:=by linarith
  have bb : b≤b+h:=by linarith
  have slot (t:ℝ) : (∫ s,F (s,t) ∂μ)=h*(T0 t+(t-(a+h/2))*T1 t):=by
    dsimp only [μ,shockRitzCellMeasure];rw [←intervalIntegral.integral_of_le aa]
    exact (shock_ritz_cell_affine a (a+h) t (T0 t) (T1 t)).trans (by ring)
  simp_rw [slot];rw [integral_const_mul,mul_div_cancel_left₀ _ hp.ne']
  dsimp only [ν,shockRitzCellMeasure];rw [←intervalIntegral.integral_of_le bb,←shock_ritz_cell_shift]
  let A:=fun u:ℝ=>T0 (b+u)+u*T1 (b+u)
  let B:=fun u:ℝ=>(b-(a+h/2))*T1 (b+u)
  have f : (fun u:ℝ=>T0 (b+u)+(b+u-(a+h/2))*T1 (b+u))=fun u=>A u+B u:=by funext u;dsimp only [A,B];ring
  have ac:Continuous A:=by dsimp only [A];fun_prop
  have bc:Continuous B:=by dsimp only [B];fun_prop
  rw [f,intervalIntegral.integral_add (ac.intervalIntegrable ..) (bc.intervalIntegrable ..)]
  dsimp only [B];rw [intervalIntegral.integral_const_mul]
end KS.Stability
