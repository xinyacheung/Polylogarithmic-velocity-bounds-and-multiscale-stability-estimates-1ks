import KS.Stability.PhysicalSpace.SlopeNaturalSource
import KS.Stability.PhysicalSpace.LinearizedHeightInverse
open MeasureTheory Set SchwartzMap
open scoped NNReal
namespace KS.Stability

theorem evolution_on_H1_derivative (v : ℝ≥0) (hv : 0 < v) (P : H1) :
    evolutionD1 0 v hv (h1ToL2 P) = evolution 0 v (h1D1 P) := by
  apply fourierL2.injective
  apply Lp.ext
  filter_upwards [coeFn_fourierL2_evolutionD1 0 v hv (h1ToL2 P),
    coeFn_fourierL2_evolution 0 v (h1D1 P),coeFn_fourierL2_h1D1 P] with ω h₁ h₂ h₃
  simp only [h₁,h₂,h₃,derivativeFrequencyMultiplier,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc,mul_left_comm,mul_comm]

/-- The derivative of the same physical primitive satisfies the real-lag
Duhamel estimate needed at the last smoothing window. The free term uses
only the L² norm of the incoming primitive, even for large initial slope. -/
theorem primitive_smoothing_duhamel (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P) (t : TimeInterval T) (ht : 0 < t.val)
    (M : ℝ) (hcap : ∀ a : TimeInterval T, ∀ x, |physicalKSHeightSlope φ hφ ((s:ℝ)+a.val) x| ≤ M) :
    let z := heightSlopeTrajectory T P
    ∃ G : ℝ → L2, IntervalIntegrable G volume 0 t.val ∧
      (∀ r ∈ Ioo 0 t.val, ‖G r‖ ≤ 2*Real.exp ((1/2:ℝ)*T.val)*(t.val-r)^(-(1/4:ℝ))*
        (M*‖z (projIcc 0 T.val T.property r)‖)) ∧
      ‖z t‖ ≤ 2*Real.exp ((1/2:ℝ)*T.val)*t.val^(-(1/4:ℝ))*‖h1ToL2 p‖+
        ∫ r in (0:ℝ)..t.val, ‖G r‖ := by
  intro z
  let u := shiftedKSHeightSlope φ hφ s T
  let G := fun r => duhamelOriginalIntegrand 0 T u z t r + duhamelOriginalIntegrand 0 T z u t r
  have h₁ := intervalIntegrable_duhamelOriginalIntegrand 0 T u z t
  have h₂ := intervalIntegrable_duhamelOriginalIntegrand 0 T z u t
  have hM : 0 ≤ M := (abs_nonneg _).trans (hcap t 0)
  refine ⟨G,h₁.add h₂,?_,?_⟩
  · intro r hr
    have hrT : r ∈ Icc 0 T.val := ⟨hr.1.le,hr.2.le.trans t.property.2⟩
    let a : TimeInterval T := ⟨r,hrT⟩
    let v := positiveTimeOfReal ⟨t.val-r,sub_pos.mpr hr.2⟩
    have eqτ : projIcc 0 T.val T.property r = a := projIcc_of_mem T.property hrT
    have H := (slope_physical_source_kernels φ hφ s T hs a (z a) M (hcap a) v.val v.property).1
    dsimp only [G]
    rw [duhamelOriginalIntegrand_of_mem _ _ _ _ _ _ hrT hr.2,duhamelOriginalIntegrand_of_mem _ _ _ _ _ _ hrT hr.2]
    simp only [zero_mul,Real.exp_zero,one_smul,← map_add,eqτ]
    refine H.trans ?_
    have he := Real.exp_le_exp.mpr (show (1/2:ℝ)*(t.val-r) ≤ (1/2:ℝ)*T.val from mul_le_mul_of_nonneg_left ((sub_le_self t.val hr.1.le).trans t.property.2) (by norm_num))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by norm_num)) (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _))
      (mul_nonneg hM (norm_nonneg _))
  · have H := congrArg (fun Z : Trajectory T => Z t) (hP.mild φ hφ s T p P).2
    change z t = linearTrajectory 0 T (h1D1 p) t-linearizedSlopeDuhamel T u z t at H
    simp only [linearizedSlopeDuhamel,add_apply,ContinuousMap.add_apply,
      ContinuousLinearMap.flip_apply,duhamel_apply,duhamelTrajectory_apply,duhamelValue_eq_originalIntegral,
      linearTrajectory_apply] at H
    rw [← intervalIntegral.integral_add h₁ h₂,← evolution_on_H1_derivative (timeNNReal t) ht p] at H
    have he := Real.exp_le_exp.mpr (show (1/2:ℝ)*t.val ≤ (1/2:ℝ)*T.val from mul_le_mul_of_nonneg_left t.property.2 (by norm_num))
    have hlin := norm_evolutionD1_apply_le 0 (timeNNReal t) ht (h1ToL2 p)
    simp only [sub_zero] at hlin
    rw [H]
    exact (norm_sub_le ..).trans (add_le_add (hlin.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num))
      (Real.rpow_nonneg ht.le _)) (norm_nonneg _))) (intervalIntegral.norm_integral_le_integral_norm t.property.1))

end KS.Stability
