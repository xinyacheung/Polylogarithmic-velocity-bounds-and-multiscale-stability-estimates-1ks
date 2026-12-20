import KS.Stability.Ritz.HalflineKernelData
import KS.Stability.Reverse.JointExplicitSchurTrace
open Set MeasureTheory
namespace KS.Stability
/-- The subdiagonal block on a genuine complementary primitive uses only
the weighted V first moment, the D supremum, and the rank derivative
L² mass. The second primitive is integrated without a boundary condition
at infinity; it may be a nonzero constant beyond the supported cells. -/
theorem shock_ritz_complement_block (V D b' G : ℝ→ℝ) (vm : Measurable V) (dm : Measurable D)
    (gm : Measurable G) (loc : ∀ x≥0,IntervalIntegrable G volume 0 x)
    (bm : MemLp b' 2 ritzHalfMeasure) (g2 : MemLp G 2 ritzHalfMeasure)
    (vi : IntegrableOn (fun x=>|V x| *x) (Ioi 0))
    {d c : ℝ} (_dp : 0≤d) (cp : 0<c) (cap : ∀ x>0,|D x|≤d) :
    let μ:=ritzHalfMeasure
    let P:=fun x=>∫ s in (0:ℝ)..x,G s
    let E:=∫ s,(G s)^2 ∂μ
    let A:=∫ s,|V s| *s ∂μ
    let B:=(∫ s,(b' s)^2 ∂μ);
    (-(A+d+B/c)*E)≤(∫ x,V x*(P x)^2 ∂μ)+(∫ x,D x*(G x)^2 ∂μ)-(∫ x,b' x*G x ∂μ)^2/c := by
  intro μ P E A B
  have E0 : 0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  have B0 : 0≤B:=integral_nonneg (fun _=>sq_nonneg _)
  have good : ∀ᵐ x ∂μ,0<x:=ae_restrict_mem measurableSet_Ioi
  have gi : Integrable (fun x=>(G x)^2) μ:=g2.integrable_sq
  have pc : ∀ᵐ x ∂μ,(P x)^2≤x*E:=by
    filter_upwards [good] with x xp
    have H:=(shock_ritz_primitive_moments G xp.le (loc x xp.le) gi).1
    have eq : (fun s=>|ritzStep x s*G s|)=(Ioc 0 x).indicator (fun s=>|G s|):=by
      funext s;by_cases m:s∈Ioc 0 x <;> simp [ritzStep,m]
    rw [eq,ritzHalfMeasure,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (0:ℝ) x⊆Ioi 0 from fun _ h=>h.1),←intervalIntegral.integral_of_le xp.le] at H
    have small : |P x|≤∫ s in (0:ℝ)..x,|G s|:=by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm xp.le (f:=G)
    exact (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) small 2 : (P x)^2≤_).trans H
  have pm : AEStronglyMeasurable P μ:=by
    obtain ⟨_,sm,_⟩:=shock_ritz_halfline_kernel_data G gm loc
    apply (sm.stronglyMeasurable.integral_prod_right' (ν:=μ)).aestronglyMeasurable.congr
    filter_upwards [good] with x xp
    have eq : (fun s=>ritzStep x s*G s)=(Ioc 0 x).indicator G:=by
      funext s;by_cases m:s∈Ioc 0 x <;> simp [ritzStep,m]
    change (∫ s,ritzStep x s*G s ∂ritzHalfMeasure)=_
    rw [eq,ritzHalfMeasure,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (0:ℝ) x⊆Ioi 0 from fun _ h=>h.1),←intervalIntegral.integral_of_le xp.le]
  have pv : ∀ᵐ x ∂μ,‖V x*(P x)^2‖≤(|V x| *x)*E:=by
    filter_upwards [pc] with x h
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (P x)),mul_assoc]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have pd : ∀ᵐ x ∂μ,‖D x*(G x)^2‖≤d*(G x)^2:=by
    filter_upwards [good] with x xp
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (G x))]
    exact mul_le_mul_of_nonneg_right (cap x xp) (sq_nonneg _)
  have Iv : Integrable (fun x=>V x*(P x)^2) μ:=(vi.mul_const E).mono' (vm.aestronglyMeasurable.mul (pm.pow 2)) pv
  have Id : Integrable (fun x=>D x*(G x)^2) μ:=(gi.const_mul d).mono' (dm.mul (gm.pow_const 2)).aestronglyMeasurable pd
  have vlow:=integral_mono_ae Iv.neg (vi.mul_const E) (pv.mono (fun x hx=>(neg_le_abs _).trans hx))
  have dlow:=integral_mono_ae Id.neg (gi.const_mul d) (pd.mono (fun x hx=>(neg_le_abs _).trans hx))
  simp only [Pi.neg_apply] at vlow dlow
  rw [integral_neg,integral_mul_const] at vlow
  rw [integral_neg,integral_const_mul] at dlow
  have cs:=shell_time_cauchy μ (fun x=>b' x*G x) (fun x=>|b' x|) (fun x=>|G x|) 1
    zero_le_one (memLp_one_iff_integrable.mp (bm.fun_mul (r:=1) g2)) bm.norm g2.norm
    (Filter.Eventually.of_forall fun _=>abs_nonneg _) (Filter.Eventually.of_forall fun _=>abs_nonneg _) (Filter.Eventually.of_forall fun _=>by simp [abs_mul])
  simp only [one_mul,sq_abs] at cs
  have sq:=pow_le_pow_left₀ (abs_nonneg _) cs 2
  rw [sq_abs,mul_pow,Real.sq_sqrt B0,Real.sq_sqrt E0] at sq
  have pay:=div_le_div_of_nonneg_right sq cp.le
  change _≤B*E/c at pay
  change _≤A*E at vlow
  change _≤d*E at dlow
  linarith only [vlow,dlow,pay,show B*E/c=(B/c)*E by ring]
end KS.Stability
