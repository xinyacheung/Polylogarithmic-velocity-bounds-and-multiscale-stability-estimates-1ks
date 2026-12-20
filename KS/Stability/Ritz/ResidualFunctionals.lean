import KS.Stability.Ritz.ResidualCosts
import KS.Stability.Ritz.UncutRank
import KS.Stability.Ritz.OmittedForm
open MeasureTheory Set
namespace KS.Stability
/-- Uniform errors on the actual continuous curvature test, obtained
from the same measured two residuals in all three Schur slots. -/
theorem shock_ritz_residual_functionals (v d g:ℝ→ℝ) (odd:Bool)
    (vm:Measurable v) (dm:Measurable d) (gm:Measurable g) (gi:MemLp g 2 ritzHalfMeasure)
    (loc:∀ x≥0,IntervalIntegrable g volume 0 x)
    (mom:∀ j:ℕ,IntegrableOn (fun x=>|v x| *x^j) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ),|v x| *x^j)≤(245/10^12)*((j.factorial:ℝ)/16^(j+1)) ∧
      IntegrableOn (fun x=>|d x| *x^j) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ),|d x| *x^j)≤(88/10^14)*((j.factorial:ℝ)/16^(j+1))) :
    let μ:=ritzHalfMeasure
    let R:=fun x=>∫ s,ritzRamp x s*g s ∂μ
    let S:=fun x=>∫ s,ritzStep x s*g s ∂μ
    let E:=∫ s,(g s)^2 ∂μ
    |shockRitzFreeScalar v d odd|≤16/10^12 ∧
    Integrable (fun s=>shockRitzFreeRow v d odd s*g s) μ ∧
    |∫ s,shockRitzFreeRow v d odd s*g s ∂μ|≤(16/10^12)*Real.sqrt E ∧
    Integrable (fun x=>v x*(R x)^2) μ ∧ Integrable (fun x=>d x*(S x)^2) μ ∧
    |(∫ x,v x*(R x)^2 ∂μ)+(∫ x,d x*(S x)^2 ∂μ)|≤(11/10^15)*E:=by
  intro μ R S E
  obtain ⟨cb,qb,bb⟩:=shock_ritz_residual_costs v d odd vm dm mom
  have intW (A:ℝ→ℝ) (p:ℕ) (i0:IntegrableOn (fun x=>|A x| *x^0) (Ioi 0))
      (ij:IntegrableOn (fun x=>|A x| *x^p) (Ioi 0)): IntegrableOn (fun x=>|A x| *(1+x^p)) (Ioi 0):=by
    simp only [pow_zero,mul_one] at i0
    exact (i0.add ij).congr_fun (fun x _=>by dsimp only [Pi.add_apply];ring) measurableSet_Ioi
  have Wv:=intW v 3 (mom 0).1 (mom 3).1
  have Wd:=intW d 1 (mom 0).2.2.1 (mom 1).2.2.1
  simp only [pow_one] at Wd
  have rr:=shock_ritz_uncut_rank v d g odd vm dm gm gi loc Wv Wd
  have dd:=shock_ritz_omitted_form v d g vm dm gm gi loc (mom 3).1 (by simpa only [pow_one] using (mom 1).2.2.1)
  exact ⟨cb,rr.1,rr.2.trans (mul_le_mul_of_nonneg_right bb (Real.sqrt_nonneg _)),
    dd.1,dd.2.1,dd.2.2.trans (mul_le_mul_of_nonneg_right qb (integral_nonneg (fun _=>sq_nonneg _)))⟩
end KS.Stability