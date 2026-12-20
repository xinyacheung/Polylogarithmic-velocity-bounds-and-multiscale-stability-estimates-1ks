module

public import KS.Regularity.HeightScalarTime
public import KS.Foundations.Trajectory
import KS.Foundations.TriangleIntegral
import Mathlib.Tactic.Abel

/-! # Fixed Schwartz identities for a given actual zero-order source integral -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap
open scoped NNReal
attribute [local instance] Classical.propDecidable

namespace KS

def heightSourceExtend (T : ℝ≥0) (q : C(TimeInterval T, L1)) : C(ℝ, L1) :=
  ⟨q ∘ Set.projIcc 0 (T : ℝ) T.property, q.continuous.comp continuous_projIcc⟩

theorem heightSourceExtend_of_mem (T : ℝ≥0) (q : C(TimeInterval T, L1)) (s : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)) : heightSourceExtend T q s = q ⟨s, hs⟩ :=
  congrArg q (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property hs)

/-- The actual L² source integrand, with zero as its auxiliary value on and above the diagonal. -/
def heightSourceIntegrand (T : ℝ≥0) (q : C(TimeInterval T, L1))
    (t : TimeInterval T) (s : ℝ) : L2 :=
  if hs : s < (t : ℝ) then
    endpoint0 0 (positiveTimeOfReal ⟨(t : ℝ) - s, sub_pos.mpr hs⟩).val
      (positiveTimeOfReal ⟨(t : ℝ) - s, sub_pos.mpr hs⟩).property (heightSourceExtend T q s)
  else 0

theorem heightSourceIntegrand_of_lt (T : ℝ≥0) (q : C(TimeInterval T, L1))
    (t : TimeInterval T) (s : ℝ) (hs : s < (t : ℝ)) :
    heightSourceIntegrand T q t s =
      endpoint0 0 (positiveTimeOfReal ⟨(t : ℝ) - s, sub_pos.mpr hs⟩).val
        (positiveTimeOfReal ⟨(t : ℝ) - s, sub_pos.mpr hs⟩).property (heightSourceExtend T q s) :=
  dite_eq_left hs

theorem heightSourceIntegrand_of_ge (T : ℝ≥0) (q : C(TimeInterval T, L1))
    (t : TimeInterval T) (s : ℝ) (hs : (t : ℝ) ≤ s) : heightSourceIntegrand T q t s = 0 :=
  dite_eq_right (not_lt.mpr hs)

theorem continuous_heightSourceScalarLag (T : ℝ≥0) (q : C(TimeInterval T, L1)) (ψ : Schwartz) :
    Continuous (fun p : ℝ × ℝ => heightScalarKernel ψ (p.1 - p.2) (heightSourceExtend T q p.2)) := by
  have hlag : Continuous (fun p : ℝ × ℝ => p.1 - p.2) := continuous_fst.sub continuous_snd
  have hsource : Continuous (fun p : ℝ × ℝ => heightSourceExtend T q p.2) :=
    (heightSourceExtend T q).continuous.comp continuous_snd
  have hargs := hlag.prodMk hsource
  simpa only [Function.comp_def] using (continuous_heightScalarKernel ψ).comp hargs

theorem intervalIntegrable_heightSourceScalarLag (T : ℝ≥0) (q : C(TimeInterval T, L1))
    (ψ : Schwartz) (r a b : ℝ) :
    IntervalIntegrable (fun s => heightScalarKernel ψ (r - s) (heightSourceExtend T q s)) volume a b := by
  have hargs : Continuous (fun s : ℝ => (r, s)) := continuous_const.prodMk continuous_id'
  have h := (continuous_heightSourceScalarLag T q ψ).comp hargs
  dsimp only [Function.comp_def] at h
  exact h.intervalIntegrable a b

theorem schwartzTestL2_heightIntegral (T : ℝ≥0) (q : C(TimeInterval T, L1)) (H : Trajectory T)
    (hInt : ∀ t : TimeInterval T, IntervalIntegrable (heightSourceIntegrand T q t) volume 0 (t : ℝ))
    (hRep : ∀ t : TimeInterval T, H t = ∫ s : ℝ in 0..(t : ℝ), heightSourceIntegrand T q t s)
    (ψ : Schwartz) (t : TimeInterval T) :
    schwartzTestL2 ψ (H t) =
      ∫ s : ℝ in 0..(t : ℝ), heightScalarKernel ψ ((t : ℝ) - s) (heightSourceExtend T q s) := by
  rw [hRep t, ← (schwartzTestL2 ψ).intervalIntegral_comp_comm (hInt t)]
  apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
  intro s hs
  change schwartzTestL2 ψ (heightSourceIntegrand T q t s) =
    heightScalarKernel ψ ((t : ℝ) - s) (heightSourceExtend T q s)
  rw [heightSourceIntegrand_of_lt T q t s hs.2, heightScalarKernel_of_pos ψ _ _ (sub_pos.mpr hs.2)]

theorem schwartzTestL2_heightIntegral_sub (T : ℝ≥0) (q : C(TimeInterval T, L1)) (H : Trajectory T)
    (hInt : ∀ t : TimeInterval T, IntervalIntegrable (heightSourceIntegrand T q t) volume 0 (t : ℝ))
    (hRep : ∀ t : TimeInterval T, H t = ∫ s : ℝ in 0..(t : ℝ), heightSourceIntegrand T q t s)
    (ψ : Schwartz) (t : TimeInterval T) :
    schwartzTestL2 ψ (H t) - (∫ s : ℝ in 0..(t : ℝ), schwartzTestL1 ψ (heightSourceExtend T q s)) =
      ∫ r : ℝ in 0..(t : ℝ), schwartzTestL2 (schwartzLinear 0 ψ) (trajectoryExtend T H r) := by
  let θ := schwartzLinear 0 ψ
  let K : C(ℝ × ℝ, ℂ) :=
    ⟨fun p => heightScalarKernel θ (p.1 - p.2) (heightSourceExtend T q p.2),
      continuous_heightSourceScalarLag T q θ⟩
  have htestQ : IntervalIntegrable (fun s => schwartzTestL1 ψ (heightSourceExtend T q s))
      volume 0 (t : ℝ) :=
    ((schwartzTestL1 ψ).continuous.comp (heightSourceExtend T q).continuous).intervalIntegrable 0 (t : ℝ)
  rw [schwartzTestL2_heightIntegral T q H hInt hRep ψ t,
    ← intervalIntegral.integral_sub (intervalIntegrable_heightSourceScalarLag T q ψ t 0 t) htestQ]
  calc
    _ = ∫ s : ℝ in 0..(t : ℝ), ∫ r : ℝ in s..(t : ℝ), K (r, s) := by
      apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
      intro s hs
      exact heightScalarKernel_lag_sub ψ (heightSourceExtend T q s) s t hs.2.le
    _ = ∫ r : ℝ in 0..(t : ℝ), ∫ s : ℝ in 0..r, K (r, s) :=
      (intervalIntegral_timeTriangle_swap K 0 (t : ℝ) t.property.1).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hrt : r ∈ Set.Icc (0 : ℝ) (t : ℝ) := Set.uIcc_of_le t.property.1 ▸ hr
      have hrT : r ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hrt.1, hrt.2.trans t.property.2⟩
      change (∫ s : ℝ in 0..r, K (r, s)) = schwartzTestL2 θ (trajectoryExtend T H r)
      rw [trajectoryExtend_of_mem T H r hrT]
      exact (schwartzTestL2_heightIntegral T q H hInt hRep θ ⟨r, hrT⟩).symm

theorem heightFormula_initial (T : ℝ≥0) (q : C(TimeInterval T, L1)) (H : Trajectory T)
    (hRep : ∀ t : TimeInterval T, H t = ∫ s : ℝ in 0..(t : ℝ), heightSourceIntegrand T q t s)
    (a₀ : L2) : (linearTrajectory 0 T a₀ - H) (initialTime T) = a₀ := by
  have hzero : H (initialTime T) = 0 := (hRep (initialTime T)).trans intervalIntegral.integral_same
  rw [ContinuousMap.sub_apply, linearTrajectory_initial, hzero, sub_zero]

theorem schwartzTestL2_heightFormula_sub (T : ℝ≥0) (q : C(TimeInterval T, L1)) (H : Trajectory T)
    (hInt : ∀ t : TimeInterval T, IntervalIntegrable (heightSourceIntegrand T q t) volume 0 (t : ℝ))
    (hRep : ∀ t : TimeInterval T, H t = ∫ s : ℝ in 0..(t : ℝ), heightSourceIntegrand T q t s)
    (a₀ : L2) (ψ : Schwartz) (t : TimeInterval T) :
    schwartzTestL2 ψ ((linearTrajectory 0 T a₀ - H) t) - schwartzTestL2 ψ a₀ =
      ∫ s : ℝ in 0..(t : ℝ),
        schwartzTestL2 (schwartzLinear 0 ψ) (trajectoryExtend T (linearTrajectory 0 T a₀ - H) s) -
          schwartzTestL1 ψ (heightSourceExtend T q s) := by
  let θ := schwartzLinear 0 ψ
  let linearTest := fun s : ℝ => schwartzTestL2 θ (trajectoryExtend T (linearTrajectory 0 T a₀) s)
  let heightTest := fun s : ℝ => schwartzTestL2 θ (trajectoryExtend T H s)
  let sourceTest := fun s : ℝ => schwartzTestL1 ψ (heightSourceExtend T q s)
  have hLinearInt : IntervalIntegrable linearTest volume 0 (t : ℝ) :=
    ((schwartzTestL2 θ).continuous.comp
      (continuous_trajectoryExtend T (linearTrajectory 0 T a₀))).intervalIntegrable 0 (t : ℝ)
  have hHInt : IntervalIntegrable heightTest volume 0 (t : ℝ) :=
    ((schwartzTestL2 θ).continuous.comp (continuous_trajectoryExtend T H)).intervalIntegrable 0 (t : ℝ)
  have hQInt : IntervalIntegrable sourceTest volume 0 (t : ℝ) :=
    ((schwartzTestL1 ψ).continuous.comp (heightSourceExtend T q).continuous).intervalIntegrable 0 (t : ℝ)
  have hlinear : schwartzTestL2 ψ (linearTrajectory 0 T a₀ t) - schwartzTestL2 ψ a₀ =
      ∫ s : ℝ in 0..(t : ℝ), linearTest s := by
    rw [linearTrajectory_apply]
    calc
      _ = ∫ s : ℝ in 0..(t : ℝ), schwartzTestL2 θ (evolution 0 s.toNNReal a₀) :=
        schwartzTestL2_evolution_sub 0 ψ a₀ (timeNNReal t)
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hst : s ∈ Set.Icc (0 : ℝ) (t : ℝ) := Set.uIcc_of_le t.property.1 ▸ hs
        have hsT : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hst.1, hst.2.trans t.property.2⟩
        have htime : s.toNNReal = timeNNReal (⟨s, hsT⟩ : TimeInterval T) :=
          Real.toNNReal_of_nonneg hst.1
        dsimp only [linearTest]
        rw [trajectoryExtend_of_mem T _ s hsT, linearTrajectory_apply, htime]
  have hheight : schwartzTestL2 ψ (H t) =
      (∫ s : ℝ in 0..(t : ℝ), heightTest s) + (∫ s : ℝ in 0..(t : ℝ), sourceTest s) :=
    sub_eq_iff_eq_add.mp (schwartzTestL2_heightIntegral_sub T q H hInt hRep ψ t)
  calc
    _ = (schwartzTestL2 ψ (linearTrajectory 0 T a₀ t) - schwartzTestL2 ψ a₀) - schwartzTestL2 ψ (H t) := by
      rw [ContinuousMap.sub_apply, map_sub]
      abel
    _ = ((∫ s : ℝ in 0..(t : ℝ), linearTest s) - (∫ s : ℝ in 0..(t : ℝ), heightTest s)) -
        (∫ s : ℝ in 0..(t : ℝ), sourceTest s) := by
      rw [hlinear, hheight]
      abel
    _ = ∫ s : ℝ in 0..(t : ℝ), linearTest s - heightTest s - sourceTest s := by
      rw [intervalIntegral.integral_sub (hLinearInt.sub hHInt) hQInt,
        intervalIntegral.integral_sub hLinearInt hHInt]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro s _
      simp only [linearTest, heightTest, sourceTest, θ, trajectoryExtend, Function.comp_apply,
        ContinuousMap.sub_apply, map_sub]

end KS
