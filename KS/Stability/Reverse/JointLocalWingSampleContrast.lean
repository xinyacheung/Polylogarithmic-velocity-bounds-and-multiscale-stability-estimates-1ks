import KS.Stability.Reverse.JointLocalWingPrimitive
import KS.Stability.Reverse.JointActualSampleHeight
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- The actual flank average reads the finite-strip height and envelope slope only. -/
theorem reverse_joint_local_wing_sample_contrast (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (P Δ : ℝ→ℝ) {t a b x z r D K : ℝ} (ht : 0<t)
    (ab : a≤b) (rp : r≠0) (_dp : 0≤D) (_kp : 0≤K) :
    let U := physicalKSHeightSlope φ hφ t
    let χ := fun y => (physicalFlankKernel r rp (z-y)).re
    let s := physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r rp) z) t
    (∀ y,r⁻¹*(z-y)∈Icc (1:ℝ) 2 → y∈Icc a b) →
    ContinuousOn P (Icc a b) → (∀ y∈Icc a b,HasDerivAt Δ (U y-P y) y) → (∀ y∈Icc a b, |Δ y|≤D) → (∀ y∈Icc a b, χ y≠0 → |P y-P x|≤K) →
    |s-P x|≤K+D*(|χ a|+|χ b|+(∫ y in a..b,|deriv χ y|)) := by
  intro U χ s inside hP du depth spread
  let ρ := physicalFlankKernel r rp
  obtain ⟨_,_,positive,mass,off⟩ := physicalFlankKernel_spec r rp
  have cx : ContDiff ℝ 1 χ := Complex.reCLM.contDiff.comp
    ((ρ.smooth 1).comp (contDiff_const.sub contDiff_id))
  have pos (y : ℝ) : 0≤χ y := positive _
  have outside (y : ℝ) (hy : y∉Icc a b) : χ y=0 := by
    change (physicalFlankKernel r rp (z-y)).re=0
    rw [off _ (fun h => hy (inside y h)),Complex.zero_re]
  have restrict' (f : ℝ→ℝ) (h : ∀ y,y∉Icc a b → f y=0) :
      (∫ y in a..b,f y)=∫ y,f y := by
    rw [intervalIntegral.integral_of_le ab,←integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero h
  have one : (∫ y in a..b,χ y)=1 := (restrict' χ outside).trans
    ((integral_sub_left_eq_self (fun q : ℝ => (ρ q).re) volume z).trans mass)
  have sam : (∫ y in a..b,χ y*U y)=s := by
    rw [restrict' _ (fun y hy => by rw [outside y hy,zero_mul])]
    unfold s physicalKSFlankSample
    simp_rw [centeredLinearizedHeightKernel_apply]; rfl
  have cu : Continuous U := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous
  have G := reverse_joint_local_wing_primitive U P Δ ab χ cx du (cu.continuousOn.sub hP) depth
  have local' : |∫ y in a..b,χ y*(P y-P x)|≤K := by
    have H := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun y => |χ y*(P y-P x)|)
      (g:=fun y => χ y*K) ab ((cx.continuous.continuousOn.mul (hP.sub continuousOn_const)).abs.intervalIntegrable_of_Icc ab)
      ((cx.continuous.mul continuous_const).intervalIntegrable _ _) (fun y hy => by
        by_cases zz : χ y=0
        · simp [zz]
        · rw [abs_mul,abs_of_nonneg (pos y)]
          exact mul_le_mul_of_nonneg_left (spread y hy zz) (pos y))
    rw [intervalIntegral.integral_mul_const,one,one_mul] at H
    exact (intervalIntegral.abs_integral_le_integral_abs ab).trans H
  have fused (y : ℝ) : χ y*(U y-P y)+χ y*(P y-P x)=χ y*U y-χ y*P x := by ring
  have E := intervalIntegral.integral_add (μ:=volume) (f:=fun y => χ y*(U y-P y)) (g:=fun y => χ y*(P y-P x))
    ((cx.continuous.continuousOn.mul (cu.continuousOn.sub hP)).intervalIntegrable_of_Icc ab) ((cx.continuous.continuousOn.mul (hP.sub continuousOn_const)).intervalIntegrable_of_Icc ab)
  change (∫ y in a..b,χ y*(U y-P y)+χ y*(P y-P x))=_ at E
  simp_rw [fused] at E
  rw [intervalIntegral.integral_sub (f:=fun y => χ y*U y) (g:=fun y => χ y*P x) ((cx.continuous.mul cu).intervalIntegrable _ _) ((cx.continuous.mul continuous_const).intervalIntegrable _ _),
    sam,intervalIntegral.integral_mul_const,one,one_mul] at E
  rw [E]
  exact (abs_add_le _ _).trans ((add_le_add G local').trans_eq (add_comm _ _))
end KS.Stability

