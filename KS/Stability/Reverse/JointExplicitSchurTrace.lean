import KS.Stability.Reverse.JointContinuumRitzPayment
import KS.Stability.Estimates.ShellTimeCauchy
open MeasureTheory
namespace KS.Stability

/-- Recover a uniform norm of the true rank vector directly from the logged
matrix and truncation budgets; these contain nonnegative multiples of the
approximate rank norm and the square of its approximation error. -/
theorem reverse_joint_ritz_true_rank_norm
    {B E b cL c0 r η δ : ℝ} (B0 : 0≤B) (_E0 : 0≤E)
    (_cL0 : 0<cL) (c01 : c0≤1) (cL1 : cL≤1)
    (raw : 2*r*B≤η*c0) (rp : 0.000001≤r) (ep : 0≤η) (e1 : η≤0.0001)
    (trunc : E^2≤δ*cL) (dp : 0≤δ) (d1 : δ≤0.005333)
    (approx : b≤B+E) : b≤51 := by
  have B' : B≤50 := by
    nlinarith only [raw,mul_nonneg (sub_nonneg.mpr rp) B0,
      mul_nonneg ep (sub_nonneg.mpr c01),e1]
  have E' : E≤1 := by nlinarith only [trunc,mul_nonneg dp (sub_nonneg.mpr cL1),d1,sq_nonneg (E-1)]
  linarith

/-- Uniform shift bound for either actual half-line Schur sector, including
the original nonzero affine direction of the test. -/
theorem reverse_joint_halfline_true_shift {μ : Measure ℝ} (b g : ℝ → ℝ)
    (bm : MemLp b 2 μ) (gm : MemLp g 2 μ)
    (cap : Real.sqrt (∫ x,b x^2 ∂μ)≤51) {c : ℝ} (cp : 0.36≤c) :
    ((∫ x,b x*g x ∂μ)/c)^2≤22500*(∫ x,g x^2 ∂μ) := by
  have bi := memLp_one_iff_integrable.mp (bm.fun_mul (r:=1) gm)
  have hc := shell_time_cauchy μ (fun x => b x*g x) (fun x => |b x|) (fun x => |g x|) 1
    zero_le_one bi bm.norm gm.norm (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    (Filter.Eventually.of_forall (fun _ => by simp [abs_mul]))
  simp only [one_mul,sq_abs] at hc
  have c0 : 0<c := by linarith
  have G0 : 0≤∫ x,g x^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have up : |(∫ x,b x*g x ∂μ)/c|≤150*Real.sqrt (∫ x,g x^2 ∂μ) := by
    rw [abs_div,abs_of_pos c0]
    apply (div_le_iff₀ c0).mpr
    have cs := mul_le_mul_of_nonneg_right cap (Real.sqrt_nonneg (∫ x,g x^2 ∂μ))
    have cx := mul_nonneg (sub_nonneg.mpr cp) (Real.sqrt_nonneg (∫ x,g x^2 ∂μ))
    nlinarith only [hc,cs,cx,Real.sqrt_nonneg (∫ x,g x^2 ∂μ)]
  have sq := pow_le_pow_left₀ (abs_nonneg _) up 2
  rw [sq_abs,mul_pow,Real.sq_sqrt G0] at sq
  norm_num at sq
  exact sq

theorem reverse_joint_uniform_full_affine_rate
    (DE DO QE QO a₀ a₁ se so ce co : ℝ) (de : 0≤DE) (do' : 0≤DO)
    (ec : 0.36≤ce) (oc : 0.36≤co) (seB : se^2≤22500*DE) (soB : so^2≤22500*DO)
    (qe : 0.03*DE+ce*(a₀+se)^2≤QE) (qo : 0.03*DO+co*(a₁+so)^2≤QO) :
    (1/2000000:ℝ)*(a₀^2+a₁^2+2*(DE+DO))≤2*(QE+QO) := by
  have one (D Q a s c : ℝ) (d : 0≤D) (cs : 0.36≤c) (ss : s^2≤22500*D)
      (q : 0.03*D+c*(a+s)^2≤Q) :
      (1/2000000:ℝ)*(a^2+2*D)≤2*Q := by
    nlinarith only [q,ss,d,sq_nonneg (a+2*s),sq_nonneg (a+s),
      mul_nonneg (sub_nonneg.mpr cs) (sq_nonneg (a+s))]
  linarith only [one DE QE a₀ se ce de ec seB qe,one DO QO a₁ so co do' oc soB qo]
end KS.Stability

