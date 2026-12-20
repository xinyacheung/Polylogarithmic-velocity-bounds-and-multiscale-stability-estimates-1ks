module

public import KS.MildSolutions.HeightPrefix

/-! # The continuous half-line height from one slope and its exact restrictions -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap LineDeriv Filter
open scoped NNReal Topology

namespace KS

def globalHeightValueFromSlope (φ₀ : H1) (G : C(ℝ≥0, L2))
    (hG : ∀ T : ℝ≥0, IsWeightedMildSolution 0 T (h1D1 φ₀) (globalRestriction T G))
    (τ : ℝ≥0) : H1 :=
  finiteHeightFromGlobalSlope φ₀ G hG τ (terminalTime τ)

theorem globalHeightValueFromSlope_eq_of_le (φ₀ : H1) (G : C(ℝ≥0, L2))
    (hG : ∀ T : ℝ≥0, IsWeightedMildSolution 0 T (h1D1 φ₀) (globalRestriction T G))
    (τ S : ℝ≥0) (hτS : τ ≤ S) :
    globalHeightValueFromSlope φ₀ G hG τ =
      finiteHeightFromGlobalSlope φ₀ G hG S ⟨(τ : ℝ), τ.property, hτS⟩ :=
  (congrArg (fun Φ : C(TimeInterval τ, H1) => Φ (terminalTime τ))
    (finiteHeightFromGlobalSlope_prefix hτS φ₀ G hG)).symm

theorem continuous_globalHeightValueFromSlope (φ₀ : H1) (G : C(ℝ≥0, L2))
    (hG : ∀ T : ℝ≥0, IsWeightedMildSolution 0 T (h1D1 φ₀) (globalRestriction T G)) :
    Continuous (globalHeightValueFromSlope φ₀ G hG) := by
  apply continuous_iff_continuousAt.mpr
  intro τ
  let S := τ + 1
  have hτS : τ < S := lt_add_of_pos_right τ zero_lt_one
  let fixed : ℝ≥0 → H1 := fun s =>
    finiteHeightFromGlobalSlope φ₀ G hG S (Set.projIcc 0 (S : ℝ) S.property (s : ℝ))
  have hfixed : Continuous fixed :=
    (finiteHeightFromGlobalSlope φ₀ G hG S).continuous.comp
      (continuous_projIcc.comp NNReal.continuous_coe)
  have hlocal : globalHeightValueFromSlope φ₀ G hG =ᶠ[𝓝 τ] fixed := by
    filter_upwards [eventually_lt_nhds hτS] with s hs
    have hmem : (s : ℝ) ∈ Set.Icc (0 : ℝ) (S : ℝ) := ⟨s.property, hs.le⟩
    calc
      _ = finiteHeightFromGlobalSlope φ₀ G hG S ⟨(s : ℝ), hmem⟩ :=
        globalHeightValueFromSlope_eq_of_le φ₀ G hG s S hs.le
      _ = fixed s := congrArg (finiteHeightFromGlobalSlope φ₀ G hG S)
        (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (S : ℝ)) S.property hmem).symm
  exact hfixed.continuousAt.congr_of_eventuallyEq hlocal

def heightFromGlobalSlope (φ₀ : H1) (G : C(ℝ≥0, L2))
    (hG : ∀ T : ℝ≥0, IsWeightedMildSolution 0 T (h1D1 φ₀) (globalRestriction T G)) : C(ℝ≥0, H1) :=
  ⟨globalHeightValueFromSlope φ₀ G hG, continuous_globalHeightValueFromSlope φ₀ G hG⟩

def globalHeightRestriction (T : ℝ≥0) (Φ : C(ℝ≥0, H1)) : C(TimeInterval T, H1) :=
  ⟨fun t => Φ (timeNNReal t), Φ.continuous.comp (continuous_timeNNReal T)⟩

theorem globalHeightRestriction_apply (T : ℝ≥0) (Φ : C(ℝ≥0, H1)) (t : TimeInterval T) :
    globalHeightRestriction T Φ t = Φ (timeNNReal t) := rfl

theorem globalHeightRestriction_terminalTime (T : ℝ≥0) (Φ : C(ℝ≥0, H1)) :
    globalHeightRestriction T Φ (terminalTime T) = Φ T := rfl

theorem globalHeightRestriction_heightFromGlobalSlope (T : ℝ≥0) (φ₀ : H1) (G : C(ℝ≥0, L2))
    (hG : ∀ S : ℝ≥0, IsWeightedMildSolution 0 S (h1D1 φ₀) (globalRestriction S G)) :
    globalHeightRestriction T (heightFromGlobalSlope φ₀ G hG) = finiteHeightFromGlobalSlope φ₀ G hG T := by
  apply ContinuousMap.ext
  intro t
  exact globalHeightValueFromSlope_eq_of_le φ₀ G hG (timeNNReal t) T t.property.2

theorem heightFromGlobalSlope_initial (φ₀ : H1) (G : C(ℝ≥0, L2))
    (hG : ∀ T : ℝ≥0, IsWeightedMildSolution 0 T (h1D1 φ₀) (globalRestriction T G)) :
    heightFromGlobalSlope φ₀ G hG 0 = φ₀ := by
  change globalHeightRestriction 0 (heightFromGlobalSlope φ₀ G hG) (initialTime 0) = φ₀
  rw [globalHeightRestriction_heightFromGlobalSlope]
  exact mildHeightH1Trajectory_initial 0 φ₀ (h1D1 φ₀) (globalRestriction 0 G) (hG 0) rfl

theorem h1D1_heightFromGlobalSlope (φ₀ : H1) (G : C(ℝ≥0, L2))
    (hG : ∀ T : ℝ≥0, IsWeightedMildSolution 0 T (h1D1 φ₀) (globalRestriction T G)) (τ : ℝ≥0) :
    h1D1 (heightFromGlobalSlope φ₀ G hG τ) = G τ := by
  change h1D1 (globalHeightRestriction τ (heightFromGlobalSlope φ₀ G hG) (terminalTime τ)) = G τ
  rw [globalHeightRestriction_heightFromGlobalSlope]
  exact h1D1_mildHeightH1Trajectory τ φ₀ (h1D1 φ₀) (globalRestriction τ G) (hG τ) rfl (terminalTime τ)

theorem heightFromGlobalSlope_derivative (φ₀ : H1) (G : C(ℝ≥0, L2))
    (hG : ∀ T : ℝ≥0, IsWeightedMildSolution 0 T (h1D1 φ₀) (globalRestriction T G)) (τ : ℝ≥0) :
    (G τ : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (h1ToL2 (heightFromGlobalSlope φ₀ G hG τ) : 𝓢'(ℝ, ℂ)) := by
  rw [← h1D1_heightFromGlobalSlope φ₀ G hG τ]
  exact h1D1_toDistribution _

theorem h1ToL2_heightFromGlobalSlope_formula (φ₀ : H1) (G : C(ℝ≥0, L2))
    (hG : ∀ T : ℝ≥0, IsWeightedMildSolution 0 T (h1D1 φ₀) (globalRestriction T G))
    (T : ℝ≥0) (t : TimeInterval T) :
    h1ToL2 (heightFromGlobalSlope φ₀ G hG (timeNNReal t)) =
      heightL2Trajectory T φ₀ (globalRestriction T G) t := by
  change h1ToL2 (globalHeightRestriction T (heightFromGlobalSlope φ₀ G hG) t) = _
  rw [globalHeightRestriction_heightFromGlobalSlope]
  exact h1ToL2_mildHeightH1Trajectory T φ₀ (h1D1 φ₀) (globalRestriction T G) (hG T) rfl t

theorem heightFromGlobalSlope_integral (φ₀ : H1) (G : C(ℝ≥0, L2))
    (hG : ∀ T : ℝ≥0, IsWeightedMildSolution 0 T (h1D1 φ₀) (globalRestriction T G))
    (T : ℝ≥0) (t : TimeInterval T) :
    h1ToL2 (heightFromGlobalSlope φ₀ G hG (timeNNReal t)) =
      evolution 0 (timeNNReal t) (h1ToL2 φ₀) -
        ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T (globalRestriction T G) t s := by
  change h1ToL2 (globalHeightRestriction T (heightFromGlobalSlope φ₀ G hG) t) = _
  rw [globalHeightRestriction_heightFromGlobalSlope]
  exact mildHeightH1Trajectory_integral T φ₀ (h1D1 φ₀) (globalRestriction T G) (hG T) rfl t

end KS
