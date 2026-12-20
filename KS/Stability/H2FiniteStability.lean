module

public import KS.Regularity.MildH2Regularity
public import KS.Stability.MildFiniteStability

/-! # Fixed-window differences of the original H² slope formula -/

@[expose] public section
noncomputable section
open scoped NNReal

namespace KS

theorem duhamelH2_square_sub (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    duhamelH2 η T u u - duhamelH2 η T v v =
      duhamelH2 η T (u - v) u + duhamelH2 η T v (u - v) := by
  apply ContinuousMap.ext
  intro t
  apply h2ToL2_injective
  simpa only [ContinuousMap.sub_apply, ContinuousMap.add_apply, h2ToL2.map_sub, h2ToL2.map_add,
    h2ToL2_duhamelH2] using congrArg (fun D : Trajectory T => D t) (duhamel_square_sub η T u v)

theorem h2N2_sub_le (U V : H2) : h2N2 (U - V) ≤ h2N2 U + h2N2 V := by
  simpa only [h2N2, map_sub] using norm_sub_le (h2Jphys U) (h2Jphys V)

theorem h2N2_duhamelH2_square_sub_le (η : ℝ) (T : ℝ≥0) (u v : Trajectory T)
    (t : TimeInterval T) :
    h2N2 (duhamelH2 η T u u t - duhamelH2 η T v v t) ≤
      h2EndpointTimeBound η T * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hsquare := congrArg (fun D : H2Trajectory T => D t) (duhamelH2_square_sub η T u v)
  simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply] at hsquare
  rw [hsquare]
  calc
    _ ≤ h2N2 (duhamelH2 η T (u - v) u t) + h2N2 (duhamelH2 η T v (u - v) t) := by
      simpa only [h2N2, map_add] using
        norm_add_le (h2Jphys (duhamelH2 η T (u - v) u t)) (h2Jphys (duhamelH2 η T v (u - v) t))
    _ ≤ h2EndpointTimeBound η T * (‖u - v‖ * ‖u‖) +
        h2EndpointTimeBound η T * (‖v‖ * ‖u - v‖) :=
      add_le_add (h2N2_duhamelH2_le_on η T (u - v) u t) (h2N2_duhamelH2_le_on η T v (u - v) t)
    _ = _ := by ring

theorem norm_duhamelH2_square_sub_le (η : ℝ) (T : ℝ≥0) (u v : Trajectory T) :
    ‖duhamelH2 η T u u - duhamelH2 η T v v‖ ≤
      h2EndpointTimeBound η T * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro t
  rw [ContinuousMap.sub_apply]
  exact (norm_le_h2N2 _).trans (h2N2_duhamelH2_square_sub_le η T u v t)

theorem norm_evolutionH2_apply_le (η : ℝ) (t : ℝ≥0) (U : H2) :
    ‖evolutionH2 η t U‖ ≤ Real.exp ((1 / 4 - η) * (t : ℝ)) * ‖U‖ := by
  simpa only [← BesselPotentialSpace.norm_toLp_eq (evolutionH2 η t U),
    ← BesselPotentialSpace.norm_toLp_eq U, evolutionH2_toLp] using norm_evolution_apply_le η t U.toLp

theorem exp_quarter_timeNNReal_le (T : ℝ≥0) (t : TimeInterval T) :
    Real.exp ((1 / 4 : ℝ) * (timeNNReal t : ℝ)) ≤ Real.exp ((T : ℝ) / 4) := by
  apply Real.exp_le_exp.mpr
  change (1 / 4 : ℝ) * (t : ℝ) ≤ (T : ℝ) / 4
  linarith [t.property.2]

theorem mildH2Trajectory_sub_apply (T : ℝ≥0) (U₀ V₀ : H2) (u v : Trajectory T)
    (t : TimeInterval T) :
    mildH2Trajectory 0 T U₀ u t - mildH2Trajectory 0 T V₀ v t =
      evolutionH2 0 (timeNNReal t) (U₀ - V₀) - (duhamelH2 0 T u u t - duhamelH2 0 T v v t) := by
  rw [mildH2Trajectory_apply, mildH2Trajectory_apply, map_sub, sub_sub_sub_comm]

theorem norm_mildH2Trajectory_sub_le (T : ℝ≥0) (U₀ V₀ : H2) (u v : Trajectory T) :
    ‖mildH2Trajectory 0 T U₀ u - mildH2Trajectory 0 T V₀ v‖ ≤
      Real.exp ((T : ℝ) / 4) * ‖U₀ - V₀‖ + h2EndpointTimeBound 0 T * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro t
  rw [ContinuousMap.sub_apply, mildH2Trajectory_sub_apply]
  have hlinear := norm_evolutionH2_apply_le 0 (timeNNReal t) (U₀ - V₀)
  rw [sub_zero] at hlinear
  have hduhamel := (duhamelH2 0 T u u - duhamelH2 0 T v v).norm_coe_le_norm t
  exact (norm_sub_le _ _).trans (add_le_add
    (hlinear.trans (mul_le_mul_of_nonneg_right (exp_quarter_timeNNReal_le T t) (norm_nonneg _)))
    (hduhamel.trans (norm_duhamelH2_square_sub_le 0 T u v)))

theorem h2N2_mildH2Trajectory_sub_le (T : ℝ≥0) (U₀ V₀ : H2) (u v : Trajectory T)
    (t : TimeInterval T) :
    h2N2 (mildH2Trajectory 0 T U₀ u t - mildH2Trajectory 0 T V₀ v t) ≤
      Real.exp ((T : ℝ) / 4) * h2N2 (U₀ - V₀) +
        h2EndpointTimeBound 0 T * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  rw [mildH2Trajectory_sub_apply]
  have hlinear := h2N2_evolutionH2_le 0 (timeNNReal t) (U₀ - V₀)
  rw [sub_zero] at hlinear
  exact (h2N2_sub_le _ _).trans (add_le_add
    (hlinear.trans (mul_le_mul_of_nonneg_right (exp_quarter_timeNNReal_le T t) (h2N2_nonneg _)))
    (h2N2_duhamelH2_square_sub_le 0 T u v t))

theorem norm_h2Jphys_comp_mildH2Trajectory_sub_le (T : ℝ≥0) (U₀ V₀ : H2) (u v : Trajectory T) :
    ‖(⟨h2Jphys, h2Jphys.continuous⟩ : C(H2, L2)).comp
      (mildH2Trajectory 0 T U₀ u - mildH2Trajectory 0 T V₀ v)‖ ≤
      Real.exp ((T : ℝ) / 4) * h2N2 (U₀ - V₀) +
        h2EndpointTimeBound 0 T * (‖u‖ + ‖v‖) * ‖u - v‖ :=
  (ContinuousMap.norm_le_of_nonempty _).mpr (h2N2_mildH2Trajectory_sub_le T U₀ V₀ u v)

/-- Two real mild slopes on one low-order comparison ball, with the original H² lifts. -/
theorem mildH2Trajectory_sub_le_on_real_mild (T R : ℝ≥0) (U₀ V₀ : H2) (u v : Trajectory T)
    (hu : IsWeightedMildSolution 0 T (h2ToL2 U₀) u) (hv : IsWeightedMildSolution 0 T (h2ToL2 V₀) v)
    (hrealU : RealTrajectory T u) (hrealV : RealTrajectory T v)
    (hU : ‖h2ToL2 U₀‖ ≤ (R : ℝ)) (hV : ‖h2ToL2 V₀‖ ≤ (R : ℝ)) :
    let U := mildH2Trajectory 0 T U₀ u
    let V := mildH2Trajectory 0 T V₀ v
    let E := Real.exp ((T : ℝ) / 4)
    let M := (finiteComparisonRadius T R : ℝ)
    let B := h2EndpointTimeBound 0 T
    let L := finiteMildLipschitzConstant T R
    let K := 2 * M * B * L
    (∀ t : TimeInterval T, h2ToL2 (U t) = u t ∧ h2ToL2 (V t) = v t) ∧
    (‖U - V‖ ≤ E * ‖U₀ - V₀‖ + K * ‖h2ToL2 U₀ - h2ToL2 V₀‖) ∧
    (‖U - V‖ ≤ (E + K) * ‖U₀ - V₀‖) ∧
    (∀ t : TimeInterval T,
      h2N2 (U t - V t) ≤ E * h2N2 (U₀ - V₀) + K * ‖h2ToL2 U₀ - h2ToL2 V₀‖) ∧
    (‖(⟨h2Jphys, h2Jphys.continuous⟩ : C(H2, L2)).comp (U - V)‖ ≤
      E * h2N2 (U₀ - V₀) + K * ‖h2ToL2 U₀ - h2ToL2 V₀‖) := by
  let M : ℝ := finiteComparisonRadius T R
  let B := h2EndpointTimeBound 0 T
  let L := finiteMildLipschitzConstant T R
  let K := 2 * M * B * L
  let E := Real.exp ((T : ℝ) / 4)
  have hM : 0 ≤ M := (finiteComparisonRadius T R).property
  have hB : 0 ≤ B := h2EndpointTimeBound_nonneg 0 T
  have hL : 0 ≤ L := zero_le_one.trans (one_le_finiteMildLipschitzConstant T R)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hnu : ‖u‖ ≤ M := norm_mild_le_finiteComparisonRadius T R _ u hU hu hrealU
  have hnv : ‖v‖ ≤ M := norm_mild_le_finiteComparisonRadius T R _ v hV hv hrealV
  have hsize : ‖u‖ + ‖v‖ ≤ 2 * M := by linarith
  have hdiff : ‖u - v‖ ≤ L * ‖h2ToL2 U₀ - h2ToL2 V₀‖ :=
    norm_mild_sub_le_finiteMildLipschitzConstant T R _ _ u v hU hV hu hv hrealU hrealV
  have hnonlinear : B * (‖u‖ + ‖v‖) * ‖u - v‖ ≤ K * ‖h2ToL2 U₀ - h2ToL2 V₀‖ := by
    calc
      _ ≤ (B * (2 * M)) * (L * ‖h2ToL2 U₀ - h2ToL2 V₀‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsize hB) hdiff (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [K]; ring
  have hstandard := (norm_mildH2Trajectory_sub_le T U₀ V₀ u v).trans (add_le_add le_rfl hnonlinear)
  refine ⟨fun t => ⟨h2ToL2_mildH2Trajectory 0 T U₀ u hu t, h2ToL2_mildH2Trajectory 0 T V₀ v hv t⟩,
    hstandard, hstandard.trans ?_, fun t => (h2N2_mildH2Trajectory_sub_le T U₀ V₀ u v t).trans
      (add_le_add le_rfl hnonlinear),
    (norm_h2Jphys_comp_mildH2Trajectory_sub_le T U₀ V₀ u v).trans (add_le_add le_rfl hnonlinear)⟩
  have hinit : ‖h2ToL2 U₀ - h2ToL2 V₀‖ ≤ ‖U₀ - V₀‖ := by
    rw [← h2ToL2.map_sub]
    exact norm_h2ToL2_le _
  calc
    E * ‖U₀ - V₀‖ + K * ‖h2ToL2 U₀ - h2ToL2 V₀‖ ≤ E * ‖U₀ - V₀‖ + K * ‖U₀ - V₀‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hinit hK)
    _ = (E + K) * ‖U₀ - V₀‖ := (add_mul _ _ _).symm

end KS
