import KS.Stability.Ritz.ScriptSector
open Set MeasureTheory
namespace KS.Stability
noncomputable def shockRitzCellMeasure (a h:ℝ):Measure ℝ:=volume.restrict (Ioc a (a+h))
instance (a h:ℝ) : IsFiniteMeasure (shockRitzCellMeasure a h):=by
  dsimp only [shockRitzCellMeasure];infer_instance
/-- An affine section of the true symmetric kernel has exactly its
midpoint value times the interval length. Works on partial cells. -/
theorem shock_ritz_cell_affine (a b x u v:ℝ) :
    (∫ s in a..b,u+(x-s)*v)=(b-a)*(u+(x-(a+b)/2)*v):=by
  have cc : Continuous (fun s:ℝ=>(x-s)*v):=by fun_prop
  rw [intervalIntegral.integral_add (f:=fun _ : ℝ=>u) (g:=fun s:ℝ=>(x-s)*v) intervalIntegrable_const (cc.intervalIntegrable ..),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_sub (f:=fun _:ℝ=>x) (g:=fun s:ℝ=>s) intervalIntegrable_const (continuous_id.intervalIntegrable ..),
    intervalIntegral.integral_const,intervalIntegral.integral_const,integral_id]
  simp only [smul_eq_mul];ring
theorem shock_ritz_cell_product_integrable {a b h:ℝ} {F:ℝ×ℝ→ℝ} (fc:Continuous F):
    Integrable F ((shockRitzCellMeasure a h).prod (shockRitzCellMeasure b h)):=by
  rw [shockRitzCellMeasure,shockRitzCellMeasure,Measure.prod_restrict]
  exact (fc.continuousOn.integrableOn_compact (μ:=volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
/-- Translation identifies the physical CDF moment with the script's
literal zero-based local integration variable. -/
theorem shock_ritz_cell_shift (a h:ℝ) (F:ℝ→ℝ) :
    (∫ u in (0:ℝ)..h,F (a+u))=∫ x in a..a+h,F x:=by
  simpa only [add_zero] using intervalIntegral.integral_comp_add_left (f:=F) (a:=0) (b:=h) a
end KS.Stability