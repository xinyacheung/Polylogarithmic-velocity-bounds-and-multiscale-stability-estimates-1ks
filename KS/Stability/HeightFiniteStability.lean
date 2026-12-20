module

public import KS.Stability.MildFiniteStability
public import KS.Stability.HeightDuhamelStability
public import KS.MildSolutions.GlobalHeightProperties

/-! # Fixed-window stability of the physical height and its actual initial-data map -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace KS

theorem norm_mildHeightH1Trajectory_sub_le (T : ℝ≥0) (φ₀ ψ₀ : H1) (u v : Trajectory T)
    (hu : IsWeightedMildSolution 0 T (h1D1 φ₀) u)
    (hv : IsWeightedMildSolution 0 T (h1D1 ψ₀) v) :
    ‖mildHeightH1Trajectory T φ₀ (h1D1 φ₀) u hu rfl -
      mildHeightH1Trajectory T ψ₀ (h1D1 ψ₀) v hv rfl‖ ≤
      Real.exp ((T : ℝ) / 4) * ‖h1ToL2 (φ₀ - ψ₀)‖ +
        (heightDuhamelBound T * (‖u‖ + ‖v‖) + physicalFrequencyScale⁻¹) * ‖u - v‖ := by
  let Φ := mildHeightH1Trajectory T φ₀ (h1D1 φ₀) u hu rfl
  let Ψ := mildHeightH1Trajectory T ψ₀ (h1D1 ψ₀) v hv rfl
  let E := Real.exp ((T : ℝ) / 4)
  let B := heightDuhamelBound T * (‖u‖ + ‖v‖)
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hB : 0 ≤ B :=
    mul_nonneg (heightDuhamelBound_nonneg T) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hc : 0 ≤ physicalFrequencyScale⁻¹ := inv_nonneg.mpr physicalFrequencyScale_pos.le
  have hlinear : linearTrajectoryBound 0 T = E := by
    unfold linearTrajectoryBound E
    rw [sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    congr 1
    ring
  have hformula : heightL2Trajectory T φ₀ u - heightL2Trajectory T ψ₀ v =
      linearTrajectory 0 T (h1ToL2 (φ₀ - ψ₀)) -
        (heightDuhamelTrajectory T u - heightDuhamelTrajectory T v) := by
    rw [heightL2Trajectory, heightL2Trajectory, sub_sub_sub_comm, ← linearTrajectory_sub,
      ← h1ToL2.map_sub]
  have hheight : ‖heightL2Trajectory T φ₀ u - heightL2Trajectory T ψ₀ v‖ ≤
      E * ‖h1ToL2 (φ₀ - ψ₀)‖ + B * ‖u - v‖ := by
    rw [hformula]
    have hlin := norm_linearTrajectory_le 0 T (h1ToL2 (φ₀ - ψ₀))
    rw [hlinear] at hlin
    exact (norm_sub_le _ _).trans (add_le_add hlin (norm_heightDuhamelTrajectory_sub_le T u v))
  change ‖Φ - Ψ‖ ≤ E * ‖h1ToL2 (φ₀ - ψ₀)‖ + (B + physicalFrequencyScale⁻¹) * ‖u - v‖
  apply (ContinuousMap.norm_le _ (add_nonneg (mul_nonneg hE (norm_nonneg _))
    (mul_nonneg (add_nonneg hB hc) (norm_nonneg _)))).mpr
  intro t
  rw [ContinuousMap.sub_apply]
  have hP₀ :
      h1ToL2 (Φ t - Ψ t) = (heightL2Trajectory T φ₀ u - heightL2Trajectory T ψ₀ v) t := by
    rw [h1ToL2.map_sub, ContinuousMap.sub_apply]
    exact congrArg₂ (· - ·) (h1ToL2_mildHeightH1Trajectory T φ₀ (h1D1 φ₀) u hu rfl t)
      (h1ToL2_mildHeightH1Trajectory T ψ₀ (h1D1 ψ₀) v hv rfl t)
  have hP₁ : h1D1 (Φ t - Ψ t) = (u - v) t := by
    rw [h1D1.map_sub, ContinuousMap.sub_apply]
    exact congrArg₂ (· - ·) (h1D1_mildHeightH1Trajectory T φ₀ (h1D1 φ₀) u hu rfl t)
      (h1D1_mildHeightH1Trajectory T ψ₀ (h1D1 ψ₀) v hv rfl t)
  calc
    ‖Φ t - Ψ t‖ ≤ ‖h1ToL2 (Φ t - Ψ t)‖ + physicalFrequencyScale⁻¹ * ‖h1D1 (Φ t - Ψ t)‖ :=
      norm_le_h1_graphNorm _
    _ ≤ (E * ‖h1ToL2 (φ₀ - ψ₀)‖ + B * ‖u - v‖) + physicalFrequencyScale⁻¹ * ‖u - v‖ := by
      rw [hP₀, hP₁]
      exact add_le_add
        ((norm_trajectory_apply_le T (heightL2Trajectory T φ₀ u - heightL2Trajectory T ψ₀ v) t).trans hheight)
        (mul_le_mul_of_nonneg_left (norm_trajectory_apply_le T (u - v) t) hc)
    _ = _ := by rw [add_mul, add_assoc]

theorem norm_mildHeightH1Trajectory_sub_le_components (T R : ℝ≥0) (φ₀ ψ₀ : H1) (u v : Trajectory T)
    (hu : IsWeightedMildSolution 0 T (h1D1 φ₀) u)
    (hv : IsWeightedMildSolution 0 T (h1D1 ψ₀) v)
    (hrealU : RealTrajectory T u) (hrealV : RealTrajectory T v)
    (hφ : ‖h1D1 φ₀‖ ≤ (R : ℝ)) (hψ : ‖h1D1 ψ₀‖ ≤ (R : ℝ)) :
    ‖mildHeightH1Trajectory T φ₀ (h1D1 φ₀) u hu rfl -
      mildHeightH1Trajectory T ψ₀ (h1D1 ψ₀) v hv rfl‖ ≤
      Real.exp ((T : ℝ) / 4) * ‖h1ToL2 (φ₀ - ψ₀)‖ +
        (2 * (finiteComparisonRadius T R : ℝ) * heightDuhamelBound T + physicalFrequencyScale⁻¹) *
          finiteMildLipschitzConstant T R * ‖h1D1 (φ₀ - ψ₀)‖ := by
  let M := finiteComparisonRadius T R
  let B := heightDuhamelBound T
  let L := finiteMildLipschitzConstant T R
  have hB : 0 ≤ B := heightDuhamelBound_nonneg T
  have hU := norm_mild_le_finiteComparisonRadius T R (h1D1 φ₀) u hφ hu hrealU
  have hV := norm_mild_le_finiteComparisonRadius T R (h1D1 ψ₀) v hψ hv hrealV
  have hsize : ‖u‖ + ‖v‖ ≤ 2 * (M : ℝ) := by
    change ‖u‖ ≤ (M : ℝ) at hU
    change ‖v‖ ≤ (M : ℝ) at hV
    linarith
  have hcoeff : B * (‖u‖ + ‖v‖) + physicalFrequencyScale⁻¹ ≤
      2 * (M : ℝ) * B + physicalFrequencyScale⁻¹ := by
    rw [mul_comm (2 * (M : ℝ)) B]
    exact add_le_add (mul_le_mul_of_nonneg_left hsize hB) le_rfl
  have hcoeff₀ : 0 ≤ 2 * (M : ℝ) * B + physicalFrequencyScale⁻¹ :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) M.property) hB)
      (inv_nonneg.mpr physicalFrequencyScale_pos.le)
  have hslope := norm_mild_sub_le_finiteMildLipschitzConstant T R (h1D1 φ₀) (h1D1 ψ₀)
    u v hφ hψ hu hv hrealU hrealV
  rw [← h1D1.map_sub] at hslope
  refine (norm_mildHeightH1Trajectory_sub_le T φ₀ ψ₀ u v hu hv).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ (2 * (M : ℝ) * B + physicalFrequencyScale⁻¹) * ‖u - v‖ :=
      mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    _ ≤ (2 * (M : ℝ) * B + physicalFrequencyScale⁻¹) * (L * ‖h1D1 (φ₀ - ψ₀)‖) :=
      mul_le_mul_of_nonneg_left hslope hcoeff₀
    _ = _ := (mul_assoc (2 * (M : ℝ) * B + physicalFrequencyScale⁻¹) L ‖h1D1 (φ₀ - ψ₀)‖).symm

/-- The finite parameter constant for the full physical height graph. -/
def finiteHeightLipschitzConstant (T R : ℝ≥0) : ℝ :=
  Real.exp ((T : ℝ) / 4) +
    (2 * physicalFrequencyScale * (finiteComparisonRadius T R : ℝ) * heightDuhamelBound T + 1) *
      finiteMildLipschitzConstant T R

theorem finiteHeightLipschitzConstant_nonneg (T R : ℝ≥0) : 0 ≤ finiteHeightLipschitzConstant T R :=
  add_nonneg (Real.exp_nonneg _) (mul_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) physicalFrequencyScale_pos.le)
      (finiteComparisonRadius T R).property) (heightDuhamelBound_nonneg T)) zero_le_one)
    (zero_le_one.trans (one_le_finiteMildLipschitzConstant T R)))

theorem norm_mildHeightH1Trajectory_sub_le_finiteHeightLipschitzConstant
    (T R : ℝ≥0) (φ₀ ψ₀ : H1) (u v : Trajectory T)
    (hu : IsWeightedMildSolution 0 T (h1D1 φ₀) u)
    (hv : IsWeightedMildSolution 0 T (h1D1 ψ₀) v)
    (hrealU : RealTrajectory T u) (hrealV : RealTrajectory T v)
    (hφ : ‖h1D1 φ₀‖ ≤ (R : ℝ)) (hψ : ‖h1D1 ψ₀‖ ≤ (R : ℝ)) :
    ‖mildHeightH1Trajectory T φ₀ (h1D1 φ₀) u hu rfl -
      mildHeightH1Trajectory T ψ₀ (h1D1 ψ₀) v hv rfl‖ ≤
      finiteHeightLipschitzConstant T R * ‖φ₀ - ψ₀‖ := by
  let c := physicalFrequencyScale
  let M := finiteComparisonRadius T R
  let E := Real.exp ((T : ℝ) / 4)
  let B := heightDuhamelBound T
  let L := finiteMildLipschitzConstant T R
  have hc : 0 < c := physicalFrequencyScale_pos
  have hcoeff : 0 ≤ (2 * (M : ℝ) * B + c⁻¹) * L :=
    mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) M.property)
      (heightDuhamelBound_nonneg T)) (inv_nonneg.mpr hc.le))
      (zero_le_one.trans (one_le_finiteMildLipschitzConstant T R))
  have hcancel : (2 * (M : ℝ) * B + c⁻¹) * c = 2 * c * (M : ℝ) * B + 1 := by
    rw [add_mul, inv_mul_cancel₀ hc.ne']
    ring
  calc
    _ ≤ E * ‖h1ToL2 (φ₀ - ψ₀)‖ + (2 * (M : ℝ) * B + c⁻¹) * L * ‖h1D1 (φ₀ - ψ₀)‖ :=
      norm_mildHeightH1Trajectory_sub_le_components T R φ₀ ψ₀ u v hu hv hrealU hrealV hφ hψ
    _ ≤ E * ‖φ₀ - ψ₀‖ + (2 * (M : ℝ) * B + c⁻¹) * L * (c * ‖φ₀ - ψ₀‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_h1ToL2_le _) (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_h1D1_le _) hcoeff)
    _ = _ := by
      change _ = (E + (2 * c * (M : ℝ) * B + 1) * L) * ‖φ₀ - ψ₀‖
      rw [← hcancel]
      ring

abbrev RealH1 := {φ : H1 // star (h1ToL2 φ) = h1ToL2 φ}

def finiteHeightSolutionMap (T : ℝ≥0) (φ : RealH1) : C(TimeInterval T, H1) :=
  let f := h1D1 φ.val
  let hf := h1D1_star_fixed φ.val φ.property
  let u := finiteSlopeSolutionMap T ⟨f, hf⟩
  mildHeightH1Trajectory T φ.val f u (globalSolution_isWeightedMildSolution f hf T) rfl

theorem finiteHeightSolutionMap_initial (T : ℝ≥0) (φ : RealH1) :
    finiteHeightSolutionMap T φ (initialTime T) = φ.val :=
  mildHeightH1Trajectory_initial T φ.val (h1D1 φ.val) _
    (globalSolution_isWeightedMildSolution (h1D1 φ.val) (h1D1_star_fixed φ.val φ.property) T) rfl

theorem finiteHeightSolutionMap_slope (T : ℝ≥0) (φ : RealH1) (t : TimeInterval T) :
    h1D1 (finiteHeightSolutionMap T φ t) =
      finiteSlopeSolutionMap T ⟨h1D1 φ.val, h1D1_star_fixed φ.val φ.property⟩ t :=
  h1D1_mildHeightH1Trajectory T φ.val (h1D1 φ.val) _
    (globalSolution_isWeightedMildSolution (h1D1 φ.val) (h1D1_star_fixed φ.val φ.property) T) rfl t

theorem finiteHeightSolutionMap_integral (T : ℝ≥0) (φ : RealH1) (t : TimeInterval T) :
    h1ToL2 (finiteHeightSolutionMap T φ t) = evolution 0 (timeNNReal t) (h1ToL2 φ.val) -
      ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T
        (finiteSlopeSolutionMap T ⟨h1D1 φ.val, h1D1_star_fixed φ.val φ.property⟩) t s :=
  mildHeightH1Trajectory_integral T φ.val (h1D1 φ.val) _
    (globalSolution_isWeightedMildSolution (h1D1 φ.val) (h1D1_star_fixed φ.val φ.property) T) rfl t

theorem finiteHeightSolutionMap_real (T : ℝ≥0) (φ : RealH1) (t : TimeInterval T) :
    star (h1ToL2 (finiteHeightSolutionMap T φ t)) = h1ToL2 (finiteHeightSolutionMap T φ t) :=
  mildHeightH1Trajectory_real T φ.val (h1D1 φ.val) _
    (globalSolution_isWeightedMildSolution (h1D1 φ.val) (h1D1_star_fixed φ.val φ.property) T) rfl
    φ.property (real_globalRestriction_globalSolution (h1D1 φ.val) (h1D1_star_fixed φ.val φ.property) T) t

theorem norm_finiteHeightSolutionMap_sub_le (T R : ℝ≥0) (φ ψ : RealH1)
    (hφ : ‖h1D1 φ.val‖ ≤ (R : ℝ)) (hψ : ‖h1D1 ψ.val‖ ≤ (R : ℝ)) :
    ‖finiteHeightSolutionMap T φ - finiteHeightSolutionMap T ψ‖ ≤
      finiteHeightLipschitzConstant T R * ‖φ.val - ψ.val‖ :=
  norm_mildHeightH1Trajectory_sub_le_finiteHeightLipschitzConstant T R φ.val ψ.val _ _
    (globalSolution_isWeightedMildSolution (h1D1 φ.val) (h1D1_star_fixed φ.val φ.property) T)
    (globalSolution_isWeightedMildSolution (h1D1 ψ.val) (h1D1_star_fixed ψ.val ψ.property) T)
    (real_globalRestriction_globalSolution (h1D1 φ.val) (h1D1_star_fixed φ.val φ.property) T)
    (real_globalRestriction_globalSolution (h1D1 ψ.val) (h1D1_star_fixed ψ.val ψ.property) T) hφ hψ

theorem lipschitzOnWith_finiteHeightSolutionMap (T R : ℝ≥0) :
    LipschitzOnWith (Real.toNNReal (finiteHeightLipschitzConstant T R)) (finiteHeightSolutionMap T)
      {φ : RealH1 | ‖h1D1 φ.val‖ ≤ (R : ℝ)} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro φ hφ ψ hψ
  simp only [Subtype.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (finiteHeightLipschitzConstant_nonneg T R)]
  exact norm_finiteHeightSolutionMap_sub_le T R φ ψ hφ hψ

theorem locallyLipschitz_finiteHeightSolutionMap (T : ℝ≥0) :
    LocallyLipschitz (finiteHeightSolutionMap T) := by
  intro φ
  let c := physicalFrequencyScale
  have hc : 0 ≤ c := physicalFrequencyScale_pos.le
  let R : ℝ≥0 := ⟨‖h1D1 φ.val‖ + c, add_nonneg (norm_nonneg _) hc⟩
  refine ⟨_, _, Metric.closedBall_mem_nhds φ (by norm_num : (0 : ℝ) < 1),
    (lipschitzOnWith_finiteHeightSolutionMap T R).mono ?_⟩
  intro ψ hψ
  have hd : ‖ψ.val - φ.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] using hψ
  change ‖h1D1 ψ.val‖ ≤ ‖h1D1 φ.val‖ + c
  calc
    ‖h1D1 ψ.val‖ = ‖h1D1 (ψ.val - φ.val) + h1D1 φ.val‖ := by rw [h1D1.map_sub, sub_add_cancel]
    _ ≤ ‖h1D1 (ψ.val - φ.val)‖ + ‖h1D1 φ.val‖ := norm_add_le _ _
    _ ≤ c * ‖ψ.val - φ.val‖ + ‖h1D1 φ.val‖ := add_le_add (norm_h1D1_le _) le_rfl
    _ ≤ ‖h1D1 φ.val‖ + c := by linarith [mul_le_mul_of_nonneg_left hd hc]

theorem continuous_finiteHeightSolutionMap (T : ℝ≥0) : Continuous (finiteHeightSolutionMap T) :=
  (locallyLipschitz_finiteHeightSolutionMap T).continuous

theorem finiteHeightSolutionMap_eq_globalHeightRestriction (T : ℝ≥0) (φ : RealH1) :
    finiteHeightSolutionMap T φ = globalHeightRestriction T (globalHeight φ.val φ.property) := by
  rw [globalHeightRestriction_globalHeight]
  rfl

theorem finiteHeightSolutionMap_eq_globalHeightRestrictions (T : ℝ≥0) :
    finiteHeightSolutionMap T = fun φ : RealH1 => globalHeightRestriction T (globalHeight φ.val φ.property) :=
  funext (finiteHeightSolutionMap_eq_globalHeightRestriction T)

theorem lipschitzOnWith_globalHeightRestriction (T R : ℝ≥0) :
    LipschitzOnWith (Real.toNNReal (finiteHeightLipschitzConstant T R))
      (fun φ : RealH1 => globalHeightRestriction T (globalHeight φ.val φ.property))
      {φ : RealH1 | ‖h1D1 φ.val‖ ≤ (R : ℝ)} := by
  rw [← finiteHeightSolutionMap_eq_globalHeightRestrictions]
  exact lipschitzOnWith_finiteHeightSolutionMap T R

theorem locallyLipschitz_globalHeightRestriction (T : ℝ≥0) :
    LocallyLipschitz (fun φ : RealH1 => globalHeightRestriction T (globalHeight φ.val φ.property)) := by
  rw [← finiteHeightSolutionMap_eq_globalHeightRestrictions]
  exact locallyLipschitz_finiteHeightSolutionMap T

theorem continuous_globalHeightRestriction (T : ℝ≥0) :
    Continuous (fun φ : RealH1 => globalHeightRestriction T (globalHeight φ.val φ.property)) :=
  (locallyLipschitz_globalHeightRestriction T).continuous

end KS
