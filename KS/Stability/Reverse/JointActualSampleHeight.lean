import KS.Stability.Reverse.JointCenteredSample
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- The actual sample relative to the Galilean speed is bounded just by
that same flank's velocity oscillation. The physical positive kernel has
exact unit mass after translation and reflection. -/
theorem reverse_joint_actual_sample_height (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {t r x M speed : ℝ} (rp : r≠0) (ht : 0<t)
    (cap : ∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |physicalKSHeightSlope φ hφ t y-speed|≤M) :
    |physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r rp) x) t-speed|≤M := by
  let ρ := physicalFlankKernel r rp
  let K := fun y => (ρ (x-y)).re
  let U := physicalKSHeightSlope φ hφ t
  obtain ⟨_,_,pos,mass,off⟩ := physicalFlankKernel_spec r rp
  have intK : Integrable K := ((centeredLinearizedHeightKernel ρ x).integrable (μ:=volume)).re.congr
    (Eventually.of_forall fun y => by dsimp only [K]; rw [centeredLinearizedHeightKernel_apply]; rfl)
  have ik : (∫ y,K y)=1 := (integral_sub_left_eq_self (fun z : ℝ => (ρ z).re) volume x).trans mass
  have bound (y : ℝ) : |K y*(U y-speed)|≤M*K y := by
    rw [abs_mul,abs_of_nonneg (pos (x-y)),mul_comm M]
    by_cases h : r⁻¹*(x-y)∈Icc (1:ℝ) 2
    · exact mul_le_mul_of_nonneg_left (cap y h) (pos _)
    · simp [K,ρ,off _ h]
  have cK : Continuous K := (Complex.continuous_re.comp ρ.continuous).comp (continuous_const.sub continuous_id)
  have cU : Continuous U := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous
  have fi : Integrable (fun y => K y*(U y-speed)) := (intK.const_mul M).mono'
    (cK.mul (cU.sub continuous_const)).aestronglyMeasurable
    (Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using bound y))
  have sp (y : ℝ) : K y*U y=K y*(U y-speed)+K y*speed := by ring
  unfold physicalKSFlankSample
  simp_rw [centeredLinearizedHeightKernel_apply]
  change |(∫ y,K y*U y)-speed|≤M
  simp_rw [sp]
  rw [integral_add fi (intK.mul_const speed),integral_mul_const,ik,one_mul,add_sub_cancel_right]
  refine (abs_integral_le_integral_abs (f:=fun y => K y*(U y-speed))).trans ?_
  exact (integral_mono fi.abs (intK.const_mul M) bound).trans_eq (by rw [integral_const_mul,ik,mul_one])

theorem reverse_joint_actual_two_flank_height (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {t r x M speed : ℝ} (rp : 0<r) (ht : 0<t)
    (cap : ∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 ∨ (-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 →
      |physicalKSHeightSlope φ hφ t y-speed|≤M) :
    |physicalTwoFlankCenter φ hφ r rp t x-speed|≤M ∧
    |physicalTwoFlankHalfJump φ hφ r rp t x|≤M := by
  have P := reverse_joint_actual_sample_height φ hφ rp.ne' ht (fun y hy => cap y (.inl hy))
  have N := reverse_joint_actual_sample_height φ hφ (neg_ne_zero.mpr rp.ne') ht (fun y hy => cap y (.inr hy))
  unfold physicalTwoFlankCenter physicalTwoFlankHalfJump
  rcases abs_le.mp P with ⟨a,b⟩
  rcases abs_le.mp N with ⟨c,d⟩
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith
end KS.Stability
