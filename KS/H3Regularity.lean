module

public import KS.Foundations.H3PhysicalNorm
public import KS.Regularity.MildH3Height
public import KS.Energy.H2GlobalBound
public import KS.GlobalExistenceUniqueness

/-! # Global H³ regularity of the height solution -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace KS

/-- The closed-window H³ lift from the original slope and height formulas. -/
def h3HeightLift (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V)
    (T : ℝ≥0) : C(TimeInterval T, H3) :=
  let φ₀ := h3ToH1 V
  let hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀ := hV
  let G := globalSolution (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ)
  mildH3HeightTrajectory T V (globalRestriction T G)

theorem h3_initialSlope_real (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V) :
    star (h2ToL2 (h3D1ToH2 V)) = h2ToL2 (h3D1ToH2 V) := by
  have hφ : star (h1ToL2 (h3ToH1 V)) = h1ToL2 (h3ToH1 V) := hV
  rw [← h1D1_h3ToH1 V]
  exact h1D1_star_fixed (h3ToH1 V) hφ

theorem h3_slope_isWeightedMildSolution (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V)
    (T : ℝ≥0) :
    let φ₀ := h3ToH1 V
    let hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀ := hV
    let G := globalSolution (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ)
    IsWeightedMildSolution 0 T (h2ToL2 (h3D1ToH2 V)) (globalRestriction T G) := by
  let φ₀ := h3ToH1 V
  have hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀ := hV
  let hf := h1D1_star_fixed φ₀ hφ
  let u := globalRestriction T (globalSolution (h1D1 φ₀) hf)
  change IsWeightedMildSolution 0 T (h2ToL2 (h3D1ToH2 V)) u
  exact Eq.mp (congrArg (fun x : L2 => IsWeightedMildSolution 0 T x u) (h1D1_h3ToH1 V))
    (globalSolution_isWeightedMildSolution (h1D1 φ₀) hf T)

theorem h3_globalSolution_eq (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V) :
    let φ₀ := h3ToH1 V
    let hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀ := hV
    globalSolution (h2ToL2 (h3D1ToH2 V)) (h3_initialSlope_real V hV) =
      globalSolution (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ) :=
  globalMildSolution_unique 0 (h2ToL2 (h3D1ToH2 V)) _ _
    (globalSolution_isWeightedMildSolution (h2ToL2 (h3D1ToH2 V)) (h3_initialSlope_real V hV))
    (h3_slope_isWeightedMildSolution V hV)

theorem h3HeightLift_initial (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V) (T : ℝ≥0) :
    h3HeightLift V hV T (initialTime T) = V :=
  mildH3HeightTrajectory_initial T V _

theorem h3ToH1_comp_h3HeightLift (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V)
    (T : ℝ≥0) :
    (⟨h3ToH1, h3ToH1.continuous⟩ : C(H3, H1)).comp (h3HeightLift V hV T) =
      globalHeightRestriction T (globalHeight (h3ToH1 V) hV) := by
  have hφ : star (h1ToL2 (h3ToH1 V)) = h1ToL2 (h3ToH1 V) := hV
  calc
    _ = mildHeightH1Trajectory T (h3ToH1 V) (h2ToL2 (h3D1ToH2 V)) _
        (h3_slope_isWeightedMildSolution V hV T) (h1D1_h3ToH1 V) :=
      h3ToH1_comp_mildH3HeightTrajectory T V _ (h3_slope_isWeightedMildSolution V hV T)
    _ = _ := (globalHeightRestriction_globalHeight (h3ToH1 V) hφ T).symm

theorem h3ToH1_h3HeightLift (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V)
    (T : ℝ≥0) (t : TimeInterval T) :
    h3ToH1 (h3HeightLift V hV T t) = globalHeight (h3ToH1 V) hV (timeNNReal t) :=
  congrArg (fun X : C(TimeInterval T, H1) => X t) (h3ToH1_comp_h3HeightLift V hV T)

theorem h3D1ToH2_h3HeightLift (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V)
    (T : ℝ≥0) (t : TimeInterval T) :
    let φ₀ := h3ToH1 V
    let hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀ := hV
    let G := globalSolution (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ)
    h3D1ToH2 (h3HeightLift V hV T t) =
      mildH2Trajectory 0 T (h3D1ToH2 V) (globalRestriction T G) t :=
  h3D1ToH2_mildH3HeightTrajectory T V _ (h3_slope_isWeightedMildSolution V hV T) t

theorem h2ToL2_h3D1ToH2_h3HeightLift (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V)
    (T : ℝ≥0) (t : TimeInterval T) :
    let φ₀ := h3ToH1 V
    let hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀ := hV
    let G := globalSolution (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ)
    let H := globalHeight φ₀ hφ
    h2ToL2 (h3D1ToH2 (h3HeightLift V hV T t)) = G (timeNNReal t) ∧
    G (timeNNReal t) = h1D1 (H (timeNNReal t)) :=
  ⟨(h2ToL2_h3D1ToH2_mildH3HeightTrajectory T V _
      (h3_slope_isWeightedMildSolution V hV T) t).trans (globalRestriction_apply T _ t),
    (globalHeight_slope (h3ToH1 V) hV (timeNNReal t)).symm⟩

theorem h3ToL2_h3HeightLift (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V)
    (T : ℝ≥0) (t : TimeInterval T) :
    h3ToL2 (h3HeightLift V hV T t) =
      h1ToL2 (globalHeight (h3ToH1 V) hV (timeNNReal t)) :=
  congrArg h1ToL2 (h3ToH1_h3HeightLift V hV T t)

theorem h3HeightLift_prefix (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V)
    {b T : ℝ≥0} (hb : b ≤ T) :
    (h3HeightLift V hV T).comp (prefixTime hb) = h3HeightLift V hV b := by
  apply ContinuousMap.ext
  intro t
  apply h3ToH1_injective
  exact (h3ToH1_h3HeightLift V hV T (prefixTime hb t)).trans
    (h3ToH1_h3HeightLift V hV b t).symm

theorem eq_h3HeightLift_of_comp (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V)
    (T : ℝ≥0) (X : C(TimeInterval T, H3))
    (hX : (⟨h3ToH1, h3ToH1.continuous⟩ : C(H3, H1)).comp X =
      globalHeightRestriction T (globalHeight (h3ToH1 V) hV)) :
    X = h3HeightLift V hV T := by
  apply ContinuousMap.ext
  intro t
  exact h3ToH1_injective (congrArg (fun Y : C(TimeInterval T, H1) => Y t)
    (hX.trans (h3ToH1_comp_h3HeightLift V hV T).symm))

theorem h2N2_h3HeightLift_le_exp_of_norm_le (R : ℝ≥0)
    (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V) (hR : ‖h2ToL2 (h3D1ToH2 V)‖ ≤ (R : ℝ))
    (T : ℝ≥0) (t : TimeInterval T) :
    h2N2 (h3D1ToH2 (h3HeightLift V hV T t)) ≤
      (5 / 4 : ℝ) * Real.exp (h2GrowthRate R * (t : ℝ)) * h2N2 (h3D1ToH2 V) := by
  rw [h3D1ToH2_h3HeightLift V hV T t, ← h3_globalSolution_eq V hV]
  exact h2N2_globalSolution_le_exp_of_norm_le R (h3D1ToH2 V) (h3_initialSlope_real V hV) hR T t

theorem h2N2_h3HeightLift_le_exp (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V)
    (T : ℝ≥0) (t : TimeInterval T) :
    h2N2 (h3D1ToH2 (h3HeightLift V hV T t)) ≤
      (5 / 4 : ℝ) * Real.exp (h2GrowthRate ‖h2ToL2 (h3D1ToH2 V)‖₊ * (t : ℝ)) *
        h2N2 (h3D1ToH2 V) := by
  rw [h3D1ToH2_h3HeightLift V hV T t, ← h3_globalSolution_eq V hV]
  exact h2N2_globalSolution_le_exp (h3D1ToH2 V) (h3_initialSlope_real V hV) T t

theorem h2N2_h3HeightLift_le_exp_endpoint_of_norm_le (R : ℝ≥0)
    (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V) (hR : ‖h2ToL2 (h3D1ToH2 V)‖ ≤ (R : ℝ))
    (T : ℝ≥0) (t : TimeInterval T) :
    h2N2 (h3D1ToH2 (h3HeightLift V hV T t)) ≤
      (5 / 4 : ℝ) * Real.exp (h2GrowthRate R * (T : ℝ)) * h2N2 (h3D1ToH2 V) := by
  rw [h3D1ToH2_h3HeightLift V hV T t, ← h3_globalSolution_eq V hV]
  exact h2N2_globalSolution_le_exp_endpoint_of_norm_le R (h3D1ToH2 V)
    (h3_initialSlope_real V hV) hR T t

/-- The unique global H¹ height has compatible closed-window H³ lifts and the
physical H² slope bound, with a growth rate chosen using the initial L² slope radius. -/
theorem global_h3_regularity (R : ℝ≥0) (V : H3)
    (hV : star (h3ToL2 V) = h3ToL2 V) (hR : ‖h2ToL2 (h3D1ToH2 V)‖ ≤ (R : ℝ)) :
    let φ₀ := h3ToH1 V
    let U₀ := h3D1ToH2 V
    let hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀ := hV
    let G := globalSolution (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ)
    let H := globalHeight φ₀ hφ
    let Xi := h3HeightLift V hV
    H 0 = φ₀ ∧
    (∀ τ : ℝ≥0, star (h1ToL2 (H τ)) = h1ToL2 (H τ)) ∧
    (∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T H)) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T),
      h1ToL2 (H (timeNNReal t)) = evolution 0 (timeNNReal t) (h1ToL2 φ₀) -
        ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T (globalRestriction T G) t s) ∧
    (∀ Ψ : C(ℝ≥0, H1),
      (∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T Ψ)) → Ψ = H) ∧
    (∃! Ψ : C(ℝ≥0, H1),
      ∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T Ψ)) ∧
    (∀ T : ℝ≥0, Xi T (initialTime T) = V) ∧
    (∀ T : ℝ≥0, (⟨h3ToH1, h3ToH1.continuous⟩ : C(H3, H1)).comp (Xi T) =
      globalHeightRestriction T H) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T),
      h3D1ToH2 (Xi T t) = mildH2Trajectory 0 T U₀ (globalRestriction T G) t) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T),
      h2ToL2 (h3D1ToH2 (Xi T t)) = G (timeNNReal t) ∧
      G (timeNNReal t) = h1D1 (H (timeNNReal t))) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T), h3ToL2 (Xi T t) = h1ToL2 (H (timeNNReal t))) ∧
    (∀ {b T : ℝ≥0} (hb : b ≤ T), (Xi T).comp (prefixTime hb) = Xi b) ∧
    (∀ (T : ℝ≥0) (X : C(TimeInterval T, H3)),
      (⟨h3ToH1, h3ToH1.continuous⟩ : C(H3, H1)).comp X = globalHeightRestriction T H → X = Xi T) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T),
      h2N2 (h3D1ToH2 (Xi T t)) ≤
        (5 / 4 : ℝ) * Real.exp (h2GrowthRate R * (t : ℝ)) * h2N2 U₀) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T),
      h2N2 (h3D1ToH2 (Xi T t)) ≤
        (5 / 4 : ℝ) * Real.exp (h2GrowthRate R * (T : ℝ)) * h2N2 U₀) := by
  have hφ : star (h1ToL2 (h3ToH1 V)) = h1ToL2 (h3ToH1 V) := hV
  rcases global_existence_uniqueness (h3ToH1 V) hφ with
    ⟨hinit, _, _, _, hreal, hWP, hIntegral, _, _, _, hUnique, hExistsUnique⟩
  exact ⟨hinit, hreal, hWP, hIntegral, hUnique, hExistsUnique,
    h3HeightLift_initial V hV, h3ToH1_comp_h3HeightLift V hV,
    h3D1ToH2_h3HeightLift V hV, h2ToL2_h3D1ToH2_h3HeightLift V hV,
    h3ToL2_h3HeightLift V hV, fun hb => h3HeightLift_prefix V hV hb,
    eq_h3HeightLift_of_comp V hV, h2N2_h3HeightLift_le_exp_of_norm_le R V hV hR,
    h2N2_h3HeightLift_le_exp_endpoint_of_norm_le R V hV hR⟩

/-- Global H³ regularity with the exact initial physical L² slope radius. -/
theorem global_h3_regularity_at_initial_norm (V : H3) (hV : star (h3ToL2 V) = h3ToL2 V) :
    let φ₀ := h3ToH1 V
    let U₀ := h3D1ToH2 V
    let hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀ := hV
    let G := globalSolution (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ)
    let H := globalHeight φ₀ hφ
    let R := ‖h2ToL2 U₀‖₊
    let Xi := h3HeightLift V hV
    H 0 = φ₀ ∧
    (∀ τ : ℝ≥0, star (h1ToL2 (H τ)) = h1ToL2 (H τ)) ∧
    (∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T H)) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T),
      h1ToL2 (H (timeNNReal t)) = evolution 0 (timeNNReal t) (h1ToL2 φ₀) -
        ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T (globalRestriction T G) t s) ∧
    (∀ Ψ : C(ℝ≥0, H1),
      (∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T Ψ)) → Ψ = H) ∧
    (∃! Ψ : C(ℝ≥0, H1),
      ∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T Ψ)) ∧
    (∀ T : ℝ≥0, Xi T (initialTime T) = V) ∧
    (∀ T : ℝ≥0, (⟨h3ToH1, h3ToH1.continuous⟩ : C(H3, H1)).comp (Xi T) =
      globalHeightRestriction T H) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T),
      h3D1ToH2 (Xi T t) = mildH2Trajectory 0 T U₀ (globalRestriction T G) t) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T),
      h2ToL2 (h3D1ToH2 (Xi T t)) = G (timeNNReal t) ∧
      G (timeNNReal t) = h1D1 (H (timeNNReal t))) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T), h3ToL2 (Xi T t) = h1ToL2 (H (timeNNReal t))) ∧
    (∀ {b T : ℝ≥0} (hb : b ≤ T), (Xi T).comp (prefixTime hb) = Xi b) ∧
    (∀ (T : ℝ≥0) (X : C(TimeInterval T, H3)),
      (⟨h3ToH1, h3ToH1.continuous⟩ : C(H3, H1)).comp X = globalHeightRestriction T H → X = Xi T) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T),
      h2N2 (h3D1ToH2 (Xi T t)) ≤
        (5 / 4 : ℝ) * Real.exp (h2GrowthRate R * (t : ℝ)) * h2N2 U₀) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T),
      h2N2 (h3D1ToH2 (Xi T t)) ≤
        (5 / 4 : ℝ) * Real.exp (h2GrowthRate R * (T : ℝ)) * h2N2 U₀) :=
  global_h3_regularity ‖h2ToL2 (h3D1ToH2 V)‖₊ V hV le_rfl

end KS
