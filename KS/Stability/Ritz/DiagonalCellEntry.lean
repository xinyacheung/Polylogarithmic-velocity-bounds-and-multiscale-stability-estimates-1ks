import KS.Stability.Ritz.CellIntegralTools
open Set MeasureTheory Filter
namespace KS.Stability
/-- Both genuine triangles of a single normalized cell give Z. The
positive diagonal is counted once in the pointwise kernel and has
zero area in the square, with no sampling of the boundary. -/
theorem shock_ritz_diagonal_cell_entry (T0 T1:ℝ→ℝ) (t0:Continuous T0) (t1:Continuous T1)
    {a h:ℝ} (hp:0<h):
    let μ:=shockRitzCellMeasure a h
    let Z:=(2/h)*(∫ u in (0:ℝ)..h,u*T0 (a+u))+(1/h)*(∫ u in (0:ℝ)..h,u^2*T1 (a+u))
    (∫ z:ℝ×ℝ,shockRitzKernel T0 T1 z.1 z.2 ∂μ.prod μ)/h=Z:=by
  intro μ Z
  let F:=fun z:ℝ×ℝ=>T0 z.2+(z.2-z.1)*T1 z.2
  let U:=({z:ℝ×ℝ|z.1≤z.2}).indicator F
  let V:=({z:ℝ×ℝ|z.2<z.1}).indicator (fun z=>F z.swap)
  have f : Continuous F:=by dsimp only [F];fun_prop
  have iv:Integrable V (μ.prod μ):=(shock_ritz_cell_product_integrable (f.comp continuous_swap)).indicator (measurableSet_lt measurable_snd measurable_fst)
  have iu:Integrable U (μ.prod μ):=(shock_ritz_cell_product_integrable f).indicator (measurableSet_le measurable_fst measurable_snd)
  have eq : (fun z:ℝ×ℝ=>shockRitzKernel T0 T1 z.1 z.2)=fun z=>U z+V z:=by
    funext z;by_cases m:z.1≤z.2
    · simp [shockRitzKernel,U,V,F,m,not_lt.mpr m]
    · simp [shockRitzKernel,U,V,F,m,lt_of_not_ge m]
  rw [eq,integral_add iu iv,integral_prod_symm U iu,integral_prod V iv,←integral_add iu.integral_prod_right iv.integral_prod_left]
  let H:=fun t=>(t-a)*(T0 t+(t-(a+t)/2)*T1 t)
  have one (t:ℝ) (ht:t∈Ioc a (a+h)) :
      (∫ s,U (s,t) ∂μ)+(∫ s,V (t,s) ∂μ)=2*H t:=by
    have c0 : (fun s=>U (s,t))=(Iic t).indicator (fun s=>F (s,t)):=by
      funext s;by_cases m:s≤t <;> simp [U,m]
    have c1 : (fun s=>V (t,s))=(Iio t).indicator (fun s=>F (s,t)):=by
      funext s;by_cases m:s<t <;> simp [V,m]
    have eqI : Iic t∩Ioc a (a+h)=Ioc a t:=by
      exact Set.ext (fun s=>⟨fun z=>⟨z.2.1,z.1⟩,fun z=>⟨z.2,z.1,z.2.trans ht.2⟩⟩)
    rw [c0,c1,integral_indicator measurableSet_Iic,integral_indicator measurableSet_Iio]
    have rev : (∫ s in Iio t,F (s,t) ∂μ)=∫ s in Iic t,F (s,t) ∂μ:=by
      apply setIntegral_congr_set
      exact ae_restrict_of_ae (μ:=volume) Iio_ae_eq_Iic
    rw [rev]
    dsimp only [μ,shockRitzCellMeasure]
    rw [Measure.restrict_restrict measurableSet_Iic,eqI,←intervalIntegral.integral_of_le ht.1.le]
    rw [show (∫ s in a..t,F (s,t))=H t from shock_ritz_cell_affine a t t (T0 t) (T1 t)];ring
  have good : ∀ᵐ t ∂μ,t∈Ioc a (a+h):=ae_restrict_mem measurableSet_Ioc
  rw [integral_congr_ae (good.mono one)]
  dsimp only [μ,shockRitzCellMeasure]
  rw [←intervalIntegral.integral_of_le (by linarith : a≤a+h),←shock_ritz_cell_shift]
  let A:=fun u:ℝ=>u*T0 (a+u)
  let B:=fun u:ℝ=>u^2*T1 (a+u)
  have shape : (fun u:ℝ=>2*H (a+u))=fun u=>2*A u+B u:=by funext u;dsimp only [H,A,B];ring
  have ca:Continuous (fun u=>2*A u):=by dsimp only [A];fun_prop
  have cb:Continuous B:=by dsimp only [B];fun_prop
  rw [shape,intervalIntegral.integral_add (ca.intervalIntegrable ..) (cb.intervalIntegrable ..),intervalIntegral.integral_const_mul]
  dsimp only [Z,A,B];ring
end KS.Stability