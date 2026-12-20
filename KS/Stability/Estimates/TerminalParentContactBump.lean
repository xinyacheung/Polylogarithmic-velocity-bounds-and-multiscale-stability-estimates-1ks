import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace KS.Stability

/-- A quadratically strict contact admits a smooth local Gibbs cutoff
whose derivative is supported below a fixed inner height level. -/
theorem actual_terminal_contact_bump (z₀ : ℝ × ℝ) (R α : ℝ) (rpos : 0<R) (apos : 0<α)
    (g : ℝ × ℝ → ℝ) (gc : ContinuousAt g z₀) (zero : g z₀=0)
    (gap : ∀ z∈closedBall z₀ R,g z≤ -α*(dist z z₀)^2) :
    ∃ (χ : ℝ × ℝ → ℝ) (r A : ℝ),0<r ∧ A<0 ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧
      tsupport χ⊆closedBall z₀ R ∧ (∀ z,0≤χ z) ∧
      (∀ z∈ball z₀ r,χ z=1 ∧ A≤g z) ∧
      (∀ z,fderiv ℝ χ z≠0 → g z≤A) := by
  let χ : ContDiffBump z₀ := ⟨R/2,R,by positivity,by linarith⟩
  let A := -α*(R/2)^2/2
  have neg : A<0 := by
    have H := mul_pos apos (sq_pos_of_pos (half_pos rpos))
    dsimp only [A]
    nlinarith only [H]
  have h₀ : A<g z₀ := by rw [zero]; exact neg
  have up : g ⁻¹' Ioi A ∈ 𝓝 z₀ := gc (Ioi_mem_nhds h₀)
  obtain ⟨e,ep,sub⟩ := Metric.mem_nhds_iff.mp up
  let r := min e (R/2)
  have rp : 0<r := lt_min ep (half_pos rpos)
  refine ⟨χ,r,A,rp,neg,χ.contDiff,χ.tsupport_eq.le,fun _ => χ.nonneg,?_,?_⟩
  · intro z hz
    have H := mem_ball.mp hz
    have hin : z∈closedBall z₀ χ.rIn := mem_closedBall.mpr (H.le.trans (min_le_right _ _))
    exact ⟨χ.one_of_mem_closedBall hin,(sub (mem_ball.mpr (H.trans_le (min_le_left _ _)))).le⟩
  · intro z nz
    have low : R/2≤dist z z₀ := by
      by_contra! h
      have B := χ.eventuallyEq_one_of_mem_ball (mem_ball.mpr h)
      have D := B.fderiv_eq (𝕜:=ℝ)
      change fderiv ℝ (χ : ℝ × ℝ → ℝ) z=fderiv ℝ (fun _ : ℝ × ℝ => (1:ℝ)) z at D
      rw [fderiv_const_apply] at D
      exact nz D
    have hi : z∈closedBall z₀ R := by
      by_contra h
      have B : (χ : ℝ × ℝ → ℝ)=ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
        exact χ.zero_of_le_dist (le_of_not_ge (fun hy' => hy (mem_closedBall.mpr hy')))
      have D := B.fderiv_eq (𝕜:=ℝ)
      rw [fderiv_const_apply] at D
      exact nz D
    have sq := pow_le_pow_left₀ (half_pos rpos).le low 2
    exact (gap z hi).trans (by
      have H := mul_le_mul_of_nonneg_left sq apos.le
      have Z := mul_nonneg apos.le (sq_nonneg (R/2))
      dsimp only [A]
      linarith only [H,Z])

end KS.Stability
