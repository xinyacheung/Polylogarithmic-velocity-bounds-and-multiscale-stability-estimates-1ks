module

public import KS.Stability.H2FiniteStability
public import KS.Stability.HeightDuhamelStability
public import KS.H3Regularity

/-! # Initial-height stability into the original closed-window H³ trajectory -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace KS

abbrev RealH3 := {V : H3 // star (h3ToL2 V) = h3ToL2 V}

/-- The original H³ lift on a fixed window, as a function of the physical real initial height. -/
def finiteH3HeightSolutionMap (T : ℝ≥0) (V : RealH3) : C(TimeInterval T, H3) :=
  h3HeightLift V.val V.property T

theorem finiteH3HeightSolutionMap_initial (T : ℝ≥0) (V : RealH3) :
    finiteH3HeightSolutionMap T V (initialTime T) = V.val :=
  h3HeightLift_initial V.val V.property T

theorem h3ToL2_finiteH3HeightSolutionMap (T : ℝ≥0) (V : RealH3) (t : TimeInterval T) :
    let φ₀ := h3ToH1 V.val
    let f := h1D1 φ₀
    let hf := h1D1_star_fixed φ₀ V.property
    h3ToL2 (finiteH3HeightSolutionMap T V t) =
      heightL2Trajectory T φ₀ (finiteSlopeSolutionMap T ⟨f, hf⟩) t :=
  h3ToL2_mildH3HeightTrajectory T V.val _ (h3_slope_isWeightedMildSolution V.val V.property T) t

theorem h3D1ToH2_finiteH3HeightSolutionMap (T : ℝ≥0) (V : RealH3) (t : TimeInterval T) :
    let φ₀ := h3ToH1 V.val
    let f := h1D1 φ₀
    let hf := h1D1_star_fixed φ₀ V.property
    h3D1ToH2 (finiteH3HeightSolutionMap T V t) =
      mildH2Trajectory 0 T (h3D1ToH2 V.val) (finiteSlopeSolutionMap T ⟨f, hf⟩) t :=
  h3D1ToH2_h3HeightLift V.val V.property T t

theorem h2ToL2_h3D1ToH2_finiteH3HeightSolutionMap (T : ℝ≥0) (V : RealH3) (t : TimeInterval T) :
    let φ₀ := h3ToH1 V.val
    let f := h1D1 φ₀
    let hf := h1D1_star_fixed φ₀ V.property
    h2ToL2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)) = finiteSlopeSolutionMap T ⟨f, hf⟩ t :=
  (h2ToL2_h3D1ToH2_h3HeightLift V.val V.property T t).1

theorem h3ToH1_comp_finiteH3HeightSolutionMap (T : ℝ≥0) (V : RealH3) :
    (⟨h3ToH1, h3ToH1.continuous⟩ : C(H3, H1)).comp (finiteH3HeightSolutionMap T V) =
      globalHeightRestriction T (globalHeight (h3ToH1 V.val) V.property) :=
  h3ToH1_comp_h3HeightLift V.val V.property T

theorem finiteH3HeightSolutionMap_integral (T : ℝ≥0) (V : RealH3) (t : TimeInterval T) :
    let φ₀ := h3ToH1 V.val
    let f := h1D1 φ₀
    let hf := h1D1_star_fixed φ₀ V.property
    h3ToL2 (finiteH3HeightSolutionMap T V t) = evolution 0 (timeNNReal t) (h3ToL2 V.val) -
      ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T (finiteSlopeSolutionMap T ⟨f, hf⟩) t s :=
  mildH3HeightTrajectory_integral T V.val _ (h3_slope_isWeightedMildSolution V.val V.property T) t

theorem finiteH3HeightSolutionMap_real (T : ℝ≥0) (V : RealH3) (t : TimeInterval T) :
    star (h3ToL2 (finiteH3HeightSolutionMap T V t)) = h3ToL2 (finiteH3HeightSolutionMap T V t) :=
  let h := h3ToL2_h3HeightLift V.val V.property T t
  (congrArg star h).trans ((globalHeight_real (h3ToH1 V.val) V.property (timeNNReal t)).trans h.symm)

theorem norm_mildH3HeightTrajectory_sub_le (T : ℝ≥0) (V W : H3) (u v : Trajectory T) :
    let E := Real.exp ((T : ℝ) / 4)
    let c := physicalFrequencyScale
    ‖mildH3HeightTrajectory T V u - mildH3HeightTrajectory T W v‖ ≤
      E * ‖h3ToL2 (V - W)‖ + 2 * c⁻¹ * E * ‖h3D1ToH2 (V - W)‖ +
        (heightDuhamelBound T + 2 * c⁻¹ * h2EndpointTimeBound 0 T) * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  let E := Real.exp ((T : ℝ) / 4)
  let c := physicalFrequencyScale
  let a := heightL2Trajectory T (h3ToH1 V) u
  let b := heightL2Trajectory T (h3ToH1 W) v
  have hc : 0 ≤ 2 * c⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.mpr physicalFrequencyScale_pos.le)
  have hlin : linearTrajectoryBound 0 T = E := by
    unfold linearTrajectoryBound E
    rw [sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    congr 1
    ring
  have hformula : a - b = linearTrajectory 0 T (h3ToL2 (V - W)) -
      (heightDuhamelTrajectory T u - heightDuhamelTrajectory T v) := by
    dsimp [a, b]
    rw [heightL2Trajectory, heightL2Trajectory, sub_sub_sub_comm, ← linearTrajectory_sub,
      ← h1ToL2.map_sub, ← h3ToH1.map_sub]
    rfl
  have hheight : ‖a - b‖ ≤ E * ‖h3ToL2 (V - W)‖ +
      heightDuhamelBound T * (‖u‖ + ‖v‖) * ‖u - v‖ := by
    rw [hformula]
    have h := norm_linearTrajectory_le 0 T (h3ToL2 (V - W))
    rw [hlin] at h
    exact (norm_sub_le _ _).trans (add_le_add h (norm_heightDuhamelTrajectory_sub_le T u v))
  have hslope := norm_mildH2Trajectory_sub_le T (h3D1ToH2 V) (h3D1ToH2 W) u v
  rw [← h3D1ToH2.map_sub] at hslope
  calc
    _ ≤ ‖a - b‖ + 2 * c⁻¹ *
        ‖mildH2Trajectory 0 T (h3D1ToH2 V) u - mildH2Trajectory 0 T (h3D1ToH2 W) v‖ :=
      norm_h3LiftContinuousMap_sub_le T a b _ _
    _ ≤ (E * ‖h3ToL2 (V - W)‖ + heightDuhamelBound T * (‖u‖ + ‖v‖) * ‖u - v‖) +
        2 * c⁻¹ * (E * ‖h3D1ToH2 (V - W)‖ + h2EndpointTimeBound 0 T * (‖u‖ + ‖v‖) * ‖u - v‖) :=
      add_le_add hheight (mul_le_mul_of_nonneg_left hslope hc)
    _ = _ := by ring

theorem norm_h3InitialSlope_sub_le (V W : H3) :
    ‖h1D1 (h3ToH1 V) - h1D1 (h3ToH1 W)‖ ≤ physicalFrequencyScale * ‖V - W‖ := by
  rw [← h1D1.map_sub, ← h3ToH1.map_sub, h1D1_h3ToH1]
  exact (norm_h2ToL2_le _).trans (norm_h3D1ToH2_le _)

/-- The uniform H³ comparison constant for one window and one physical L² slope ball. -/
def finiteH3HeightLipschitzConstant (T R : ℝ≥0) : ℝ :=
  let M := (finiteComparisonRadius T R : ℝ)
  3 * Real.exp ((T : ℝ) / 4) +
    (2 * physicalFrequencyScale * M * heightDuhamelBound T + 4 * M * h2EndpointTimeBound 0 T) *
      finiteMildLipschitzConstant T R

theorem finiteH3HeightLipschitzConstant_nonneg (T R : ℝ≥0) :
    0 ≤ finiteH3HeightLipschitzConstant T R := by
  have hc := physicalFrequencyScale_pos.le
  have hM : 0 ≤ (finiteComparisonRadius T R : ℝ) := (finiteComparisonRadius T R).property
  have hB₀ := heightDuhamelBound_nonneg T
  have hB₂ := h2EndpointTimeBound_nonneg 0 T
  have hL := zero_le_one.trans (one_le_finiteMildLipschitzConstant T R)
  unfold finiteH3HeightLipschitzConstant
  positivity

theorem norm_finiteH3HeightSolutionMap_sub_le_components (T R : ℝ≥0) (V W : RealH3)
    (hV : ‖h1D1 (h3ToH1 V.val)‖ ≤ (R : ℝ)) (hW : ‖h1D1 (h3ToH1 W.val)‖ ≤ (R : ℝ)) :
    let E := Real.exp ((T : ℝ) / 4)
    let c := physicalFrequencyScale
    let M := (finiteComparisonRadius T R : ℝ)
    let L := finiteMildLipschitzConstant T R
    ‖finiteH3HeightSolutionMap T V - finiteH3HeightSolutionMap T W‖ ≤
      E * ‖h3ToL2 (V.val - W.val)‖ + 2 * c⁻¹ * E * ‖h3D1ToH2 (V.val - W.val)‖ +
        (2 * M * heightDuhamelBound T + 4 * c⁻¹ * M * h2EndpointTimeBound 0 T) * L *
          ‖h1D1 (h3ToH1 V.val) - h1D1 (h3ToH1 W.val)‖ := by
  let f := h1D1 (h3ToH1 V.val)
  let g := h1D1 (h3ToH1 W.val)
  let hf := h1D1_star_fixed (h3ToH1 V.val) V.property
  let hg := h1D1_star_fixed (h3ToH1 W.val) W.property
  let u := finiteSlopeSolutionMap T ⟨f, hf⟩
  let v := finiteSlopeSolutionMap T ⟨g, hg⟩
  let M : ℝ := finiteComparisonRadius T R
  let L := finiteMildLipschitzConstant T R
  let c := physicalFrequencyScale
  let B₀ := heightDuhamelBound T
  let B₂ := h2EndpointTimeBound 0 T
  let B := B₀ + 2 * c⁻¹ * B₂
  have hM : 0 ≤ M := (finiteComparisonRadius T R).property
  have hc : 0 ≤ c⁻¹ := inv_nonneg.mpr physicalFrequencyScale_pos.le
  have hB₀ : 0 ≤ B₀ := heightDuhamelBound_nonneg T
  have hB₂ : 0 ≤ B₂ := h2EndpointTimeBound_nonneg 0 T
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnu : ‖u‖ ≤ M := norm_mild_le_finiteComparisonRadius T R f u hV
    (globalSolution_isWeightedMildSolution f hf T) (real_globalRestriction_globalSolution f hf T)
  have hnv : ‖v‖ ≤ M := norm_mild_le_finiteComparisonRadius T R g v hW
    (globalSolution_isWeightedMildSolution g hg T) (real_globalRestriction_globalSolution g hg T)
  have hsize : ‖u‖ + ‖v‖ ≤ 2 * M := by linarith
  have hdiff : ‖u - v‖ ≤ L * ‖f - g‖ :=
    norm_finiteSlopeSolutionMap_sub_le T R ⟨f, hf⟩ ⟨g, hg⟩ hV hW
  refine (norm_mildH3HeightTrajectory_sub_le T V.val W.val u v).trans (add_le_add le_rfl ?_)
  calc
    B * (‖u‖ + ‖v‖) * ‖u - v‖ ≤ (B * (2 * M)) * (L * ‖f - g‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsize hB) hdiff (norm_nonneg _) (by positivity)
    _ = (2 * M * B₀ + 4 * c⁻¹ * M * B₂) * L * ‖f - g‖ := by dsimp [B]; ring

theorem norm_finiteH3HeightSolutionMap_sub_le (T R : ℝ≥0) (V W : RealH3)
    (hV : ‖h1D1 (h3ToH1 V.val)‖ ≤ (R : ℝ)) (hW : ‖h1D1 (h3ToH1 W.val)‖ ≤ (R : ℝ)) :
    ‖finiteH3HeightSolutionMap T V - finiteH3HeightSolutionMap T W‖ ≤
      finiteH3HeightLipschitzConstant T R * ‖V.val - W.val‖ := by
  let E := Real.exp ((T : ℝ) / 4)
  let c := physicalFrequencyScale
  let M := (finiteComparisonRadius T R : ℝ)
  let B₀ := heightDuhamelBound T
  let B₂ := h2EndpointTimeBound 0 T
  let L := finiteMildLipschitzConstant T R
  let K := (2 * M * B₀ + 4 * c⁻¹ * M * B₂) * L
  let d := ‖V.val - W.val‖
  have hc : 0 < c := physicalFrequencyScale_pos
  have hcInv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hM : 0 ≤ M := (finiteComparisonRadius T R).property
  have hB₀ : 0 ≤ B₀ := heightDuhamelBound_nonneg T
  have hB₂ : 0 ≤ B₂ := h2EndpointTimeBound_nonneg 0 T
  have hL : 0 ≤ L := zero_le_one.trans (one_le_finiteMildLipschitzConstant T R)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcancel : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
  calc
    _ ≤ E * ‖h3ToL2 (V.val - W.val)‖ + 2 * c⁻¹ * E * ‖h3D1ToH2 (V.val - W.val)‖ +
        K * ‖h1D1 (h3ToH1 V.val) - h1D1 (h3ToH1 W.val)‖ :=
      norm_finiteH3HeightSolutionMap_sub_le_components T R V W hV hW
    _ ≤ E * d + 2 * c⁻¹ * E * (c * d) + K * (c * d) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (norm_h3ToL2_le _) hE)
        (mul_le_mul_of_nonneg_left (norm_h3D1ToH2_le _) (by positivity)))
        (mul_le_mul_of_nonneg_left (norm_h3InitialSlope_sub_le V.val W.val) hK)
    _ = (E + 2 * (c⁻¹ * c) * E + (2 * c * M * B₀ + 4 * (c⁻¹ * c) * M * B₂) * L) * d := by
      dsimp [K]
      ring
    _ = _ := by
      rw [hcancel]
      change _ = (3 * E + (2 * c * M * B₀ + 4 * M * B₂) * L) * d
      ring

theorem lipschitzOnWith_finiteH3HeightSolutionMap (T R : ℝ≥0) :
    LipschitzOnWith (Real.toNNReal (finiteH3HeightLipschitzConstant T R)) (finiteH3HeightSolutionMap T)
      {V : RealH3 | ‖h1D1 (h3ToH1 V.val)‖ ≤ (R : ℝ)} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro V hV W hW
  simp only [Subtype.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (finiteH3HeightLipschitzConstant_nonneg T R)]
  exact norm_finiteH3HeightSolutionMap_sub_le T R V W hV hW

theorem locallyLipschitz_finiteH3HeightSolutionMap (T : ℝ≥0) :
    LocallyLipschitz (finiteH3HeightSolutionMap T) := by
  intro V
  let c := physicalFrequencyScale
  have hc : 0 ≤ c := physicalFrequencyScale_pos.le
  let R : ℝ≥0 := ⟨‖h1D1 (h3ToH1 V.val)‖ + c, add_nonneg (norm_nonneg _) hc⟩
  refine ⟨_, _, Metric.closedBall_mem_nhds V (by norm_num : (0 : ℝ) < 1),
    (lipschitzOnWith_finiteH3HeightSolutionMap T R).mono ?_⟩
  intro W hW
  have hd : ‖W.val - V.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] using hW
  change ‖h1D1 (h3ToH1 W.val)‖ ≤ ‖h1D1 (h3ToH1 V.val)‖ + c
  calc
    _ = ‖(h1D1 (h3ToH1 W.val) - h1D1 (h3ToH1 V.val)) + h1D1 (h3ToH1 V.val)‖ := by rw [sub_add_cancel]
    _ ≤ ‖h1D1 (h3ToH1 W.val) - h1D1 (h3ToH1 V.val)‖ + ‖h1D1 (h3ToH1 V.val)‖ := norm_add_le _ _
    _ ≤ c * ‖W.val - V.val‖ + ‖h1D1 (h3ToH1 V.val)‖ :=
      add_le_add (norm_h3InitialSlope_sub_le W.val V.val) le_rfl
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hd hc]

theorem continuous_dependence_h3 (T : ℝ≥0) : Continuous (finiteH3HeightSolutionMap T) :=
  (locallyLipschitz_finiteH3HeightSolutionMap T).continuous

theorem h3N3_finiteH3HeightSolutionMap_sub_le (T R : ℝ≥0) (V W : RealH3)
    (hV : ‖h1D1 (h3ToH1 V.val)‖ ≤ (R : ℝ)) (hW : ‖h1D1 (h3ToH1 W.val)‖ ≤ (R : ℝ))
    (t : TimeInterval T) :
    h3N3 (finiteH3HeightSolutionMap T V t - finiteH3HeightSolutionMap T W t) ≤
      physicalFrequencyScale ^ 3 * finiteH3HeightLipschitzConstant T R * h3N3 (V.val - W.val) := by
  let c := physicalFrequencyScale
  let K := finiteH3HeightLipschitzConstant T R
  have hc : 0 ≤ c ^ 3 := pow_nonneg physicalFrequencyScale_pos.le _
  have hK : 0 ≤ K := finiteH3HeightLipschitzConstant_nonneg T R
  have hpoint := (finiteH3HeightSolutionMap T V - finiteH3HeightSolutionMap T W).norm_coe_le_norm t
  calc
    _ ≤ c ^ 3 * ‖finiteH3HeightSolutionMap T V t - finiteH3HeightSolutionMap T W t‖ := h3N3_le _
    _ ≤ c ^ 3 * ‖finiteH3HeightSolutionMap T V - finiteH3HeightSolutionMap T W‖ :=
      mul_le_mul_of_nonneg_left hpoint hc
    _ ≤ c ^ 3 * (K * ‖V.val - W.val‖) :=
      mul_le_mul_of_nonneg_left (norm_finiteH3HeightSolutionMap_sub_le T R V W hV hW) hc
    _ = c ^ 3 * K * ‖V.val - W.val‖ := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_h3N3 _) (mul_nonneg hc hK)

theorem h2N2_finiteH3HeightSolutionMap_slope_sub_le (T R : ℝ≥0) (V W : RealH3)
    (hV : ‖h1D1 (h3ToH1 V.val)‖ ≤ (R : ℝ)) (hW : ‖h1D1 (h3ToH1 W.val)‖ ≤ (R : ℝ))
    (t : TimeInterval T) :
    let E := Real.exp ((T : ℝ) / 4)
    let M := (finiteComparisonRadius T R : ℝ)
    let L := finiteMildLipschitzConstant T R
    h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t) - h3D1ToH2 (finiteH3HeightSolutionMap T W t)) ≤
      E * h2N2 (h3D1ToH2 (V.val - W.val)) + 2 * M * h2EndpointTimeBound 0 T * L *
        ‖h1D1 (h3ToH1 V.val) - h1D1 (h3ToH1 W.val)‖ := by
  let f := h1D1 (h3ToH1 V.val)
  let g := h1D1 (h3ToH1 W.val)
  let hf := h1D1_star_fixed (h3ToH1 V.val) V.property
  let hg := h1D1_star_fixed (h3ToH1 W.val) W.property
  let u := finiteSlopeSolutionMap T ⟨f, hf⟩
  let v := finiteSlopeSolutionMap T ⟨g, hg⟩
  have hVmatch := h1D1_h3ToH1 V.val
  have hWmatch := h1D1_h3ToH1 W.val
  have hVball : ‖h2ToL2 (h3D1ToH2 V.val)‖ ≤ (R : ℝ) := by rwa [← hVmatch]
  have hWball : ‖h2ToL2 (h3D1ToH2 W.val)‖ ≤ (R : ℝ) := by rwa [← hWmatch]
  obtain ⟨_, _, _, hphys, _⟩ := mildH2Trajectory_sub_le_on_real_mild
    T R (h3D1ToH2 V.val) (h3D1ToH2 W.val) u v
    (h3_slope_isWeightedMildSolution V.val V.property T)
    (h3_slope_isWeightedMildSolution W.val W.property T)
    (real_globalRestriction_globalSolution f hf T) (real_globalRestriction_globalSolution g hg T) hVball hWball
  have hbound := hphys t
  rw [← h3D1ToH2.map_sub, ← hVmatch, ← hWmatch] at hbound
  exact (le_of_eq (congrArg h2N2 (congrArg₂ (· - ·)
    (h3D1ToH2_finiteH3HeightSolutionMap T V t) (h3D1ToH2_finiteH3HeightSolutionMap T W t)))).trans hbound

end KS
