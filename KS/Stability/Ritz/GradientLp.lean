import KS.Stability.Ritz.GradientMass
open Set MeasureTheory Filter
namespace KS.Stability
/-- The measured one-dimensional Bd2 moment already guarantees that the
two full triangles and the true continuum kernel gradient are L². -/
theorem shock_ritz_gradient_Lp (T1 D TV : ℝ→ℝ) (tm : Measurable T1) (dm : Measurable D) (vm : Measurable TV) :
    let μ:=ritzHalfMeasure
    let M:=fun s=>s*(T1 s)^2+s*(T1 s+D s)^2+s^2*(T1 s+D s)*TV s+(s^3/3)*(TV s)^2
    Integrable M μ →
    MemLp (fun z : ℝ×ℝ=>shockRitzKernelGradient T1 D TV z.1 z.2) 2 (μ.prod μ) ∧
      (∫ z:ℝ×ℝ,(shockRitzKernelGradient T1 D TV z.1 z.2)^2 ∂μ.prod μ)=∫ s,M s ∂μ := by
  intro μ M mi
  let U:=fun z : ℝ×ℝ=>if z.1≤z.2 then (T1 z.2)^2 else 0
  let L:=fun z : ℝ×ℝ=>if z.2<z.1 then (T1 z.1+D z.1+(z.1-z.2)*TV z.1)^2 else 0
  let K:=fun z:ℝ×ℝ=>shockRitzKernelGradient T1 D TV z.1 z.2
  have sm : MeasurableSet {z:ℝ×ℝ|z.1≤z.2}:=measurableSet_le measurable_fst measurable_snd
  have sl : MeasurableSet {z:ℝ×ℝ|z.2<z.1}:=measurableSet_lt measurable_snd measurable_fst
  have comp : Measurable (fun z:ℝ×ℝ=>T1 z.1+D z.1+(z.1-z.2)*TV z.1):=
    ((tm.comp measurable_fst).add (dm.comp measurable_fst)).add ((measurable_fst.sub measurable_snd).mul (vm.comp measurable_fst))
  have um : Measurable U:=Measurable.ite sm ((tm.comp measurable_snd).pow_const 2) measurable_const
  have lm : Measurable L:=Measurable.ite sl (comp.pow_const 2) measurable_const
  have km : Measurable K:=Measurable.ite sm (tm.comp measurable_snd).neg comp.neg
  have good : ∀ᵐ s ∂μ,0<s:=ae_restrict_mem measurableSet_Ioi
  have rows (s : ℝ) (sp : 0<s) : Integrable (fun x=>U (x,s)) μ ∧ Integrable (fun x=>L (s,x)) μ ∧
      (∫ x,‖U (x,s)‖ ∂μ)+(∫ x,‖L (s,x)‖ ∂μ)=M s:=by
    let F:=fun t=>(T1 s+D s+(s-t)*TV s)^2
    have fc : Continuous F:=by dsimp only [F];fun_prop
    have ueq : (fun x:ℝ=>U (x,s))=(Iic s).indicator (fun _=>(T1 s)^2):=by
      funext x;by_cases h:x≤s <;> simp [U,h]
    have leq : (fun t:ℝ=>L (s,t))=(Iio s).indicator F:=by
      funext t;by_cases h:t<s <;> simp [L,F,h]
    have up (x) : 0≤U (x,s):=by dsimp only [U];split_ifs <;> positivity
    have lp (x) : 0≤L (s,x):=by dsimp only [L];split_ifs <;> positivity
    simp only [Real.norm_eq_abs,abs_of_nonneg (up _),abs_of_nonneg (lp _)]
    dsimp only [μ];rw [ueq,leq,ritzHalfMeasure,integrable_indicator_iff measurableSet_Iic,integrable_indicator_iff measurableSet_Iio,
      integral_indicator measurableSet_Iic,integral_indicator measurableSet_Iio]
    simp only [IntegrableOn,Measure.restrict_restrict measurableSet_Iic,Measure.restrict_restrict measurableSet_Iio,
      inter_comm (Iic s) (Ioi 0),Ioi_inter_Iic,inter_comm (Iio s) (Ioi 0),Ioi_inter_Iio]
    constructor
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le sp.le).mp intervalIntegrable_const
    constructor
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le sp.le).mp (fc.intervalIntegrable ..)).mono_set Ioo_subset_Ioc_self
    · rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le sp.le,←intervalIntegral.integral_of_le sp.le]
      exact shock_ritz_kernel_sections s (T1 s) (T1 s+D s) (TV s)
  have ul : Integrable U (μ.prod μ):=by
    apply (integrable_prod_iff' um.aestronglyMeasurable).mpr
    refine ⟨good.mono (fun x hx=>(rows x hx).1),?_⟩
    apply mi.mono' um.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    filter_upwards [good] with s sp
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>norm_nonneg _)),←(rows s sp).2.2]
    exact le_add_of_nonneg_right (integral_nonneg (fun _=>norm_nonneg _))
  have ll : Integrable L (μ.prod μ):=by
    apply (integrable_prod_iff lm.aestronglyMeasurable).mpr
    refine ⟨good.mono (fun x hx=>(rows x hx).2.1),?_⟩
    apply mi.mono' lm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [good] with s sp
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>norm_nonneg _)),←(rows s sp).2.2]
    exact le_add_of_nonneg_left (integral_nonneg (fun _=>norm_nonneg _))
  have eq : (fun z:ℝ×ℝ=>(K z)^2)=fun z=>U z+L z:=by
    funext z;by_cases h:z.1≤z.2
    · simp [K,shockRitzKernelGradient,U,L,h,not_lt.mpr h]
    · simp [K,shockRitzKernelGradient,U,L,h,lt_of_not_ge h];ring
  refine ⟨(memLp_two_iff_integrable_sq km.aestronglyMeasurable).mpr (eq ▸ ul.add ll),shock_ritz_gradient_mass T1 D TV ul ll⟩
end KS.Stability