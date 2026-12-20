import KS.Stability.DeepWings.ActualShapePayment
import KS.Stability.SeparatedScales.ReceiverClamp
open Set MeasureTheory Filter
open scoped NNReal Topology
namespace KS.Stability

noncomputable def macroFlankAmplitudeGate (a₀ x : ℝ) : ℝ := max 0 (min 1 (2*x/a₀-1))

theorem macro_flank_amplitude_gate {a₀ : ℝ} (ap : 0<a₀) (A : ℝ→ℝ) {a b : ℝ} (K : ℝ≥0)
    (lip : LipschitzOnWith K A (Icc a b)) :
    let gate:=fun t=>macroFlankAmplitudeGate a₀ (A t)
    (∀ t,0≤gate t ∧ gate t≤1) ∧ (∀ t,A t≤a₀/2 → gate t=0) ∧
    (∀ t,a₀≤A t → gate t=1) ∧
    LipschitzOnWith ⟨(2/a₀)*(K:ℝ),by positivity⟩ gate (Icc a b) := by
  intro gate
  refine ⟨(fun t=>⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩),?_,?_,?_⟩
  · intro t h
    have low : 2*A t/a₀≤1:=(div_le_iff₀ ap).mpr (by linarith only [h])
    exact max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr low))
  · intro t h
    have high : 2≤2*A t/a₀:=(le_div_iff₀ ap).mpr (by linarith only [h])
    dsimp only [gate,macroFlankAmplitudeGate]
    rw [min_eq_left (by linarith only [high]),max_eq_right zero_le_one]
  · apply LipschitzOnWith.of_dist_le_mul
    intro t ht u hu
    let x:=2*A t/a₀-1
    let y:=2*A u/a₀-1
    have d₁:=abs_min_sub_min_le_max (1:ℝ) x 1 y
    have d₂:=abs_max_sub_max_le_max (0:ℝ) (min 1 x) 0 (min 1 y)
    simp only [sub_self,abs_zero,max_eq_right (abs_nonneg (x-y)),max_eq_right (abs_nonneg (min 1 x-min 1 y))] at d₁ d₂
    have diff : x-y=(2/a₀)*(A t-A u):=by dsimp only [x,y];ring
    rw [diff,abs_mul,abs_of_pos (by positivity : 0<2/a₀)] at d₁
    change |max 0 (min 1 x)-max 0 (min 1 y)|≤(2/a₀*(K:ℝ))*dist t u
    exact (d₂.trans d₁).trans ((mul_le_mul_of_nonneg_left (lip.dist_le_mul t ht u hu) (by positivity : 0≤2/a₀)).trans_eq (by ring))
end KS.Stability
