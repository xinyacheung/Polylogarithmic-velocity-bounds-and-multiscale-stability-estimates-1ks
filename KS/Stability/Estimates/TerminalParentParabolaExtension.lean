import KS.Stability.Estimates.TerminalParentContactBump
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace KS.Stability

/-- At each interior backward-parabolic contact the actual parabolic
test agrees locally with a globally smooth test. -/
theorem actual_terminal_parabola_smooth_extension (z : ℝ × ℝ) (t x ε K : ℝ)
    (ht : z.1<t) :
    ∃ ψ : ℝ × ℝ → ℝ,ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      ψ=ᶠ[𝓝 z] fun w => K-((w.2-x)^2/2+ε)/(t-w.1) := by
  let R := (t-z.1)/2
  have Rp : 0<R := by dsimp [R]; linarith
  let χ : ContDiffBump z.1 := ⟨R/2,R,by positivity,by linarith⟩
  let den := fun s : ℝ => χ s*(t-s)+(1-χ s)
  have dp (s : ℝ) : 0<den s := by
    by_cases hz : χ s=0
    · simp [den,hz]
    · have hp : 0<χ s := lt_of_le_of_ne χ.nonneg (Ne.symm hz)
      have hs : s∈Metric.ball z.1 R := by
        have H : s∈Function.support (χ : ℝ → ℝ) := hz
        rwa [χ.support_eq] at H
      have hh := Metric.mem_ball.mp hs
      rw [Real.dist_eq] at hh
      have H : 0<t-s := by
        dsimp only [R] at hh
        linarith only [(abs_lt.mp hh).2,ht]
      exact add_pos_of_pos_of_nonneg (mul_pos hp H) (sub_nonneg.mpr χ.le_one)
  have dc : ContDiff ℝ (⊤ : ℕ∞) den := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) (χ : ℝ → ℝ) := χ.contDiff
    dsimp only [den]
    fun_prop
  let ψ := fun w : ℝ × ℝ => K-((w.2-x)^2/2+ε)/den w.1
  refine ⟨ψ,?_,?_⟩
  · have H : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => ((w.2-x)^2/2+ε)) := by fun_prop
    exact contDiff_const.sub (H.div (dc.comp contDiff_fst) (fun _ => (dp _).ne'))
  · have hu : ∀ᶠ w : ℝ × ℝ in 𝓝 z,χ w.1=1 := by
      have A : z.1∈Metric.ball z.1 χ.rIn := Metric.mem_ball_self χ.rIn_pos
      exact continuousAt_fst ((χ.eventuallyEq_one_of_mem_ball A).mono fun _ h => h)
    filter_upwards [hu] with w hw
    simp [ψ,den,hw]

end KS.Stability
