import KS.Stability.PhysicalSpace.SlopeNaturalSource
import KS.Stability.PhysicalSpace.SlopeUnweighted

open MeasureTheory Set SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- At the last conservative window, the mixed Duhamel term has a genuine
physical N₂ bound with the two integrable time kernels. -/
theorem slope_terminal_mixed_H2 (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (z : Trajectory T) (t : TimeInterval T) (ht : 0 < t.val)
    (M : ℝ) (hcap : ∀ a : TimeInterval T, ∀ x, |physicalKSHeightSlope φ hφ ((s:ℝ)+a.val) x| ≤ M) :
    let u := shiftedKSHeightSlope φ hφ s T
    h2N2 (linearizedSlopeDuhamelH2 T u z t) ≤
      Real.exp ((1/2:ℝ)*t.val)*(M*‖z‖)*((8/3:ℝ)*t.val^(3/4:ℝ)+32*t.val^(1/4:ℝ)) := by
  intro u
  let G := fun r => duhamelH2LagBase 0 T u z t r + duhamelH2LagBase 0 T z u t r
  let C := Real.exp ((1/2:ℝ)*t.val)*(M*‖z‖)
  let a := fun r : ℝ => r^(-(1/4:ℝ))
  let b := fun r : ℝ => r^(-(3/4:ℝ))
  have hI : IntervalIntegrable G volume 0 t.val :=
    (intervalIntegrable_duhamelH2LagBase 0 T u z t).add (intervalIntegrable_duhamelH2LagBase 0 T z u t)
  have hGI : IntervalIntegrable (fun r => h2Jphys (G r)) volume 0 t.val :=
    ⟨h2Jphys.integrable_comp hI.1,h2Jphys.integrable_comp hI.2⟩
  have hEq : linearizedSlopeDuhamelH2 T u z t = ∫ r in (0:ℝ)..t.val,G r := by
    change duhamelH2Value 0 T u z t+duhamelH2Value 0 T z u t=_
    rw [duhamelH2Value_eq_lagIntegral,duhamelH2Value_eq_lagIntegral]
    exact (intervalIntegral.integral_add (intervalIntegrable_duhamelH2LagBase ..) (intervalIntegrable_duhamelH2LagBase ..)).symm
  have ha : IntervalIntegrable a volume 0 t.val := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hb : IntervalIntegrable b volume 0 t.val := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hcap t 0)
  have hpt (r : ℝ) (hr : r ∈ Ioo 0 t.val) : ‖h2Jphys (G r)‖ ≤ C*(2*a r+8*b r) := by
    let v := positiveTimeOfReal ⟨r,hr.1⟩
    let q := projIcc 0 T.val T.property (t.val-r)
    have hq : t.val-r ∈ Icc 0 T.val := ⟨sub_nonneg.mpr hr.2.le,(sub_le_self _ hr.1.le).trans t.property.2⟩
    have H := (slope_physical_source_kernels φ hφ s T hs q (z q) M (hcap q) v.val v.property).2
    have hG : G r = endpoint1H2 0 v.val v.property (productL1 (u q) (z q)+productL1 (z q) (u q)) := by
      dsimp only [G]; rw [duhamelH2LagBase_of_pos _ _ _ _ _ _ hr.1,duhamelH2LagBase_of_pos _ _ _ _ _ _ hr.1]
      simp only [duhamelH2PositiveLag,zero_mul,Real.exp_zero,one_smul,map_add]
      rfl
    rw [hG]
    refine H.trans ?_
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2.le (show 0 ≤ (1/2:ℝ) by norm_num))
    have hj : 0 ≤ 2*a r+8*b r := add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.1.le _)) (mul_nonneg (by norm_num) (Real.rpow_nonneg hr.1.le _))
    have h := mul_le_mul (mul_le_mul_of_nonneg_right he hj)
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm z q) hM) (mul_nonneg hM (norm_nonneg _))
      (mul_nonneg (Real.exp_pos _).le hj)
    change Real.exp ((1/2:ℝ)*r)*(2*a r+8*b r)*(M*‖z q‖) ≤ _
    exact h.trans_eq (by dsimp only [C]; ring)
  have HI := intervalIntegral.integral_mono_on_of_le_Ioo ht.le hGI.norm
    (((ha.const_mul 2).add (hb.const_mul 8)).const_mul C) hpt
  change (∫ r in (0:ℝ)..t.val,‖h2Jphys (G r)‖) ≤ ∫ r in (0:ℝ)..t.val,C*(2*a r+8*b r) at HI
  rw [hEq,h2N2,← h2Jphys.intervalIntegral_comp_comm hI]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.le).trans (HI.trans_eq ?_)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (ha.const_mul 2) (hb.const_mul 8),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  dsimp only [a,b]
  rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -(1/4:ℝ))),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -(3/4:ℝ)))]
  norm_num [C,div_eq_mul_inv]; ring_nf; simp

end KS.Stability
