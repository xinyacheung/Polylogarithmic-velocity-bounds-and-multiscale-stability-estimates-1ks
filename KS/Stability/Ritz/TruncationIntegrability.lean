import KS.Stability.Ritz.RootResidual
open Set MeasureTheory Filter
namespace KS.Stability
/-- Derive the lower moments of the retained potential from the actual
physical moments and the measured omissions, for the same nominal slots. -/
theorem shock_ritz_truncation_integrability (V D W J:ℝ→ℝ)
    (vm:Measurable V) (dm:Measurable D) (wm:Measurable W) (jm:Measurable J)
    (tv:IntegrableOn (fun x=>|V x| *(1+x)^3) (Ioi 0)) (td:IntegrableOn (fun x=>|D x| *(1+x)) (Ioi 0))
    (ve:∀ j≤3,IntegrableOn (fun x=>|V x-W x| *x^j) (Ioi 0))
    (de:∀ j≤1,IntegrableOn (fun x=>|D x-J x| *x^j) (Ioi 0)) :
    (∀ j≤2,IntegrableOn (fun x=>V x*x^j) (Ioi 0)) ∧ (∀ j≤2,IntegrableOn (fun x=>W x*x^j) (Ioi 0)) ∧
    IntegrableOn D (Ioi 0) ∧ IntegrableOn J (Ioi 0) ∧
    IntegrableOn (fun x=>|W x| *x^3) (Ioi 0) ∧ IntegrableOn (fun x=>|J x| *x) (Ioi 0):=by
  have good : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),0<x:=ae_restrict_mem measurableSet_Ioi
  have get (A B:ℝ→ℝ) (am:Measurable A) (bm:Measurable B) (p j:ℕ) (jp:j≤p)
      (base:IntegrableOn (fun x=>|A x| *(1+x)^p) (Ioi 0)) (res:IntegrableOn (fun x=>|A x-B x| *x^j) (Ioi 0)) :
      IntegrableOn (fun x=>A x*x^j) (Ioi 0) ∧ IntegrableOn (fun x=>B x*x^j) (Ioi 0) ∧ IntegrableOn (fun x=>|B x| *x^j) (Ioi 0):=by
    have le (x:ℝ) (hx:0<x) : x^j≤(1+x)^p:=(pow_le_pow_left₀ hx.le (by linarith : x≤1+x) j).trans (pow_le_pow_right₀ (by linarith) jp)
    have ia : IntegrableOn (fun x=>A x*x^j) (Ioi 0):=by
      apply base.mono' (am.mul (measurable_id.pow_const j)).aestronglyMeasurable
      filter_upwards [good] with x hx;change ‖A x*x^j‖≤_
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hx.le j)]
      exact mul_le_mul_of_nonneg_left (le x hx) (abs_nonneg _)
    have e : IntegrableOn (fun x=>(A x-B x)*x^j) (Ioi 0):=by
      apply res.mono' ((am.sub bm).mul (measurable_id.pow_const j)).aestronglyMeasurable
      filter_upwards [good] with x hx;change ‖(A x-B x)*x^j‖≤_
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hx.le j)]
    have ib : IntegrableOn (fun x=>B x*x^j) (Ioi 0):=(ia.sub e).congr_fun (fun x _=>by dsimp only [Pi.sub_apply];ring) measurableSet_Ioi
    have ibA:IntegrableOn (fun x=>|B x*x^j|) (Ioi 0) volume:=ib.abs
    refine ⟨ia,ib,ibA.congr_fun ?_ measurableSet_Ioi⟩
    intro x hx;change |B x*x^j|= _;rw [abs_mul,show |x^j|=x^j from abs_of_nonneg (pow_nonneg (show 0≤x from hx.le) j)]
  have vv (j:ℕ) (h:j≤3):=get V W vm wm 3 j h tv (ve _ h)
  have dd (j:ℕ) (h:j≤1):=get D J dm jm 1 j h (by simpa only [pow_one] using td) (de _ h)
  refine ⟨fun j h=>(vv j (by omega)).1,fun j h=>(vv j (by omega)).2.1,?_,?_,(vv 3 le_rfl).2.2,?_⟩
  · simpa only [pow_zero,mul_one] using (dd 0 (by decide)).1
  · simpa only [pow_zero,mul_one] using (dd 0 (by decide)).2.1
  · simpa only [pow_one] using (dd 1 le_rfl).2.2
end KS.Stability