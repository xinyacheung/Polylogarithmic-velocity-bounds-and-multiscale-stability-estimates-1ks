import Lean
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import KS

/-!
# Verification of the real-line KS results

Run with `lake env lean KS/Verify.lean` after building the library.
The explicit Mathlib imports above guard against duplicate declarations in KS.
The following examples check the full signatures, including the initial data,
the order of the quantifiers, and the physical norms in the estimates.
-/

noncomputable section
open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal
namespace KS

example (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    let f := h1D1 φ₀
    let hf := h1D1_star_fixed φ₀ hφ
    let G := globalSolution f hf
    let H := globalHeight φ₀ hφ
    H 0 = φ₀ ∧
    (∀ T : ℝ≥0, globalHeightRestriction T H =
      finiteHeightFromGlobalSlope φ₀ G (globalSolution_isWeightedMildSolution f hf) T) ∧
    (∀ τ : ℝ≥0, h1D1 (H τ) = G τ) ∧
    (∀ τ : ℝ≥0, (G τ : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (h1ToL2 (H τ) : 𝓢'(ℝ, ℂ))) ∧
    (∀ τ : ℝ≥0, star (h1ToL2 (H τ)) = h1ToL2 (H τ)) ∧
    (∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T H)) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T),
      h1ToL2 (H (timeNNReal t)) = evolution 0 (timeNNReal t) (h1ToL2 φ₀) -
        ∫ s : ℝ in 0..(t : ℝ), heightDuhamelOriginalIntegrand T (globalRestriction T G) t s) ∧
    (∀ τ : ℝ≥0, ‖h1D1 (H τ)‖ ≤ Real.exp ((1 / 4 : ℝ) * (τ : ℝ)) * ‖h1D1 φ₀‖) ∧
    (∀ T τ : ℝ≥0, τ ≤ T → ‖h1D1 (H τ)‖ ≤ Real.exp ((1 / 4 : ℝ) * (T : ℝ)) * ‖h1D1 φ₀‖) ∧
    (∀ (T : ℝ≥0) (t : TimeInterval T), ‖h1ToL2 (H (timeNNReal t))‖ ≤ ‖globalHeightRestriction T H‖) ∧
    (∀ Ψ : C(ℝ≥0, H1),
      (∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T Ψ)) → Ψ = H) ∧
    (∃! Φ : C(ℝ≥0, H1), ∀ T : ℝ≥0, IsHeightSchwartzIntegralSolution T φ₀ (globalHeightRestriction T Φ)) :=
  @global_existence_uniqueness φ₀ hφ

example (R : ℝ≥0) (V : H3)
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
        (5 / 4 : ℝ) * Real.exp (h2GrowthRate R * (T : ℝ)) * h2N2 U₀) :=
  @global_h3_regularity R V hV hR

example (T : ℝ≥0) : Continuous (finiteH3HeightSolutionMap T) :=
  @continuous_dependence_h3 T

example (R : ℝ≥0) :
    ∃ C β : ℝ,0<C ∧ 0≤β ∧ ∀ (T : ℝ≥0) (V W : RealH3),
      ‖h2ToL2 (h3D1ToH2 V.val)‖≤(R:ℝ) → ‖h2ToL2 (h3D1ToH2 W.val)‖≤(R:ℝ) →
      ∀ t : TimeInterval T,
        h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)-h3D1ToH2 (finiteH3HeightSolutionMap T W t))≤
          C*Real.exp (β*t.val)*h2N2 (h3D1ToH2 (V.val-W.val)) :=
  @global_h2_slope_stability_on_ball R

example :
    ∃ C β : ℝ≥0→ℝ,(∀ R,0<C R ∧ 0≤β R) ∧ ∀ (V W : RealH3),
    let R:=‖h2ToL2 (h3D1ToH2 V.val)‖₊+‖h2ToL2 (h3D1ToH2 W.val)‖₊
    ∀ (T : ℝ≥0) (t : TimeInterval T),
      h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)-h3D1ToH2 (finiteH3HeightSolutionMap T W t))≤
        C R*Real.exp (β R*t.val)*h2N2 (h3D1ToH2 (V.val-W.val)) :=
  @global_h2_slope_stability

-- The original pointwise estimate uses a slope ball and exponent 32.
example (R : ℝ≥0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ),
      ‖h1D1 φ‖ ≤ (R : ℝ) → ∀ δ H : ℝ≥0, 0 < δ → δ ≤ 1 →
        ∃ M : ℝ, 1 ≤ M ∧ M ≤ A * (1 + Real.log (2 + ((δ : ℝ) + H.val))) ^ (32 : ℝ) ∧
          ∀ s ∈ Set.Icc (2 + (δ : ℝ)) (2 + (δ : ℝ) + H.val), ∀ x,
            |Stability.physicalKSHeightSlope φ hφ s x| ≤ M :=
  @Stability.polylog_actual_root_background R

-- Check the normalization and the coefficient of the quadratic term directly.
example (U₀ : L2) (hu : star U₀ = U₀) :
    physicalVelocity U₀ hu =
      (2 : ℝ) • globalSolution ((1 / 2 : ℝ) • U₀) (by rw [star_real_smul_L2, hu]) :=
  rfl

example (U₀ : L2) (U : C(ℝ≥0, L2)) :
    IsPhysicalVelocityMildSolution U₀ U ↔
      ∀ (T : ℝ≥0) (t : TimeInterval T),
        U (timeNNReal t) = evolution 0 (timeNNReal t) U₀ -
          (1 / 2 : ℂ) • duhamelTrajectory 0 T (globalRestriction T U) (globalRestriction T U) t :=
  Iff.rfl

-- The finite-energy statements use the physical velocity ball and exponent 13.
open scoped ENNReal

example (S : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U₀ : L2) (hu : star U₀ = U₀), ‖U₀‖ ≤ (S : ℝ) →
      ∀ t : ℝ≥0, 2 < (t : ℝ) →
        eLpNorm (physicalVelocity U₀ hu t : ℝ → ℂ) ∞ volume ≤
          ENNReal.ofReal (C * (1 + Real.log (t : ℝ)) ^ (13 : ℕ)) :=
  @velocity_linf_log_bound S

example (S : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U₀ : L2) (hu : star U₀ = U₀), ‖U₀‖ ≤ (S : ℝ) →
      IsPhysicalVelocityMildSolution U₀ (physicalVelocity U₀ hu) ∧
      physicalVelocity U₀ hu 0 = U₀ ∧
      (∀ t, star (physicalVelocity U₀ hu t) = physicalVelocity U₀ hu t) ∧
      (∀ U : C(ℝ≥0, L2), IsPhysicalVelocityMildSolution U₀ U → U = physicalVelocity U₀ hu) ∧
      ∀ t : ℝ≥0, 2 < (t : ℝ) →
        eLpNorm (physicalVelocity U₀ hu t : ℝ → ℂ) ∞ volume ≤
          ENNReal.ofReal (C * (1 + Real.log (t : ℝ)) ^ (13 : ℕ)) :=
  @velocity_linf_log_bound_unique_mild S

end KS

-- The seven main statements and their transitive axiom dependencies.
#check @KS.global_existence_uniqueness
#check @KS.global_h3_regularity
#check @KS.continuous_dependence_h3
#check @KS.global_h2_slope_stability_on_ball
#check @KS.global_h2_slope_stability
#check @KS.velocity_linf_log_bound
#check @KS.velocity_linf_log_bound_unique_mild
#check @KS.Stability.polylog_actual_root_background
#print axioms KS.global_existence_uniqueness
#print axioms KS.global_h3_regularity
#print axioms KS.continuous_dependence_h3
#print axioms KS.global_h2_slope_stability_on_ball
#print axioms KS.global_h2_slope_stability
#print axioms KS.velocity_linf_log_bound
#print axioms KS.velocity_linf_log_bound_unique_mild
#print axioms KS.physicalVelocity_initial
#print axioms KS.physicalVelocity_real
#print axioms KS.physicalVelocity_unique_mild
#print axioms KS.Stability.polylog_actual_root_background
#print axioms KS.Stability.VelocityBounds.physical_slope_pointwise_after_two
#print axioms KS.Stability.VelocityBounds.real_bounded_primitive_approximation
#print axioms KS.Stability.VelocityBounds.tendsto_real_frequency_cut
#print axioms KS.Stability.VelocityBounds.exists_real_primitive_slope_sequence
#print axioms KS.Stability.VelocityBounds.physical_amplitude_closed_transfer

-- Expand the solution predicate to expose the initial trace and nonlinear term.
open MeasureTheory
open scoped NNReal
open KS

namespace KSVerification

-- The predicate for the competing solution contains only the initial data,
-- reality condition, and the spatially tested equation on each full window.
theorem globalExistenceAndUniqueness (v : H1) (hv : star (h1ToL2 v) = h1ToL2 v) :
    ∃! Φ : C(ℝ≥0, H1), Φ 0 = v ∧
      (∀ τ : ℝ≥0, star (h1ToL2 (Φ τ)) = h1ToL2 (Φ τ)) ∧
      ∀ (T : ℝ≥0) (ψ : Schwartz) (t : TimeInterval T),
        schwartzTestL2 ψ (h1ToL2 (Φ (timeNNReal t))) - schwartzTestL2 ψ (h1ToL2 v) =
          ∫ s : ℝ in 0..(t : ℝ),
            let U := Φ (timeNNReal (Set.projIcc 0 (T : ℝ) T.property s))
            schwartzTestL2 (schwartzLinear 0 ψ) (h1ToL2 U) -
              schwartzTestL1 ψ (productL1 (h1D1 U) (h1D1 U)) :=
  let main := global_existence_uniqueness v hv
  let solves := main.2.2.2.2.2.1
  let unique := main.2.2.2.2.2.2.2.2.2.2.1
  ⟨globalHeight v hv, ⟨main.1, main.2.2.2.2.1, solves⟩, fun Φ hΦ => unique Φ hΦ.2.2⟩

theorem spatialOperator (ψ : Schwartz) (x : ℝ) :
    schwartzLinear 0 ψ x = -iteratedDeriv 2 (ψ : ℝ → ℂ) x -
      iteratedDeriv 4 (ψ : ℝ → ℂ) x := by
  simp [schwartzLinear_apply]

#check globalExistenceAndUniqueness
#print axioms globalExistenceAndUniqueness
#print axioms spatialOperator
#print axioms coeFn_productL1
#print axioms schwartzTestL2_apply
#print axioms l2_eq_of_schwartzTestL2_eq
#print axioms continuous_globalHeightRestriction
#print axioms existsUnique_globalMildSolution

end KSVerification

-- Check both the axiom dependencies of the conclusions and all declarations
-- (including private ones) in the imported project modules.
open Lean in
run_cmd do
  let endpoints := #[
    `KS.global_existence_uniqueness,
    `KS.global_h3_regularity,
    `KS.continuous_dependence_h3,
    `KS.global_h2_slope_stability_on_ball,
    `KS.global_h2_slope_stability,
    `KS.velocity_linf_log_bound,
    `KS.velocity_linf_log_bound_unique_mild,
    `KS.physicalVelocity_initial,
    `KS.physicalVelocity_real,
    `KS.physicalVelocity_unique_mild,
    `KS.Stability.polylog_actual_root_background,
    `KS.Stability.VelocityBounds.physical_slope_pointwise_after_two,
    `KS.Stability.VelocityBounds.real_bounded_primitive_approximation,
    `KS.Stability.VelocityBounds.tendsto_real_frequency_cut,
    `KS.Stability.VelocityBounds.exists_real_primitive_slope_sequence,
    `KS.Stability.VelocityBounds.physical_amplitude_closed_transfer,
    `KSVerification.globalExistenceAndUniqueness]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for decl in endpoints do
    let axioms ← collectAxioms decl
    unless axioms.all (fun ax => allowed.contains ax) do
      throwError "Unexpected axioms for {decl}: {axioms}"
  let env ← getEnv
  let mut owned : Std.HashSet Name := {}
  for mod in env.header.modules do
    let name := mod.module
    if (`KS).isPrefixOf name then
      unless mod.hasData && mod.importAll do
        throwError "Incomplete import of {name}"
      owned := owned.insert name
  unless owned.size == 2883 do
    throwError "Expected 2883 project modules, loaded {owned.size}"
  for required in #[`KS, `KS.Paper, `KS.VelocityLinfBound, `KS.MildSolutions.PhysicalVelocity,
      `KS.Stability.VelocityBounds.HeightPath, `KS.Stability.VelocityBounds.HeightMass,
      `KS.Stability.VelocityBounds.PrimitiveApproximation,
      `KS.Stability.VelocityBounds.AmplitudeTransfer] do
    unless owned.contains required do
      throwError "Missing project module {required}"
  let mut hits : Array String := #[]
  for (declName, info) in env.constants do
    if let .axiomInfo _ := info then
      if let some origin := env.getModuleIdxFor? declName then
        let moduleName := env.header.modules[origin.toNat]!.module
        if owned.contains moduleName then
          hits := hits.push s!"{moduleName}: {declName}"
  unless hits.isEmpty do
    throwError "PROJECT_AXIOM_CENSUS modules={owned.size} axioms={hits.size}\n{String.intercalate "\n" hits.toList}"
  logInfo m!"PROJECT_AXIOM_CENSUS modules={owned.size} axioms=0"
