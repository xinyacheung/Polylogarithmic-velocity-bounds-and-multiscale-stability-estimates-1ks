import KS.Stability.Reverse.JointStepPhaseEnergy
open Set MeasureTheory
namespace KS.Stability

/-- A saturating signed wing gain localizes every minimizing phase and
produces a finite global minimum, with its sharper displacement. The
far-field cutoff is kept in the same objective. -/
theorem reverse_joint_quantitative_phase_location (U χ Q : ℝ→ℝ)
    (cU : Continuous U) (cw : Continuous χ) (ck : HasCompactSupport χ) (cq : Continuous Q)
    {m a z W g E C : ℝ} (ap : 0<a) (wp : 0<W) (_gp : 0<g)
    (strict : 2*C<4*a*(g*W-E)) :
    let P := fun q => ∫ x,χ x*(U x-(if x≤q then m+a else m-a))^2
    (∀ y, |Q y-P y|≤C) →
    (∀ y,g*min |y-z| W-E≤∫ x in z..y,χ x*(m-U x)) →
    (∃ ξ,∀ y,Q ξ≤Q y) ∧ ∀ ξ,Q ξ≤Q z → |ξ-z|<W ∧ 4*a*g*|ξ-z|≤4*a*E+2*C := by
  intro P sub gain
  have E₀ (y : ℝ) : P y-P z=4*a*(∫ x in z..y,χ x*(m-U x)) :=
    reverse_joint_step_phase_energy U χ cU cw ck m a z y
  have gap (y : ℝ) : 4*a*(g*min |y-z| W-E)≤Q y-Q z+2*C := by
    have H := mul_le_mul_of_nonneg_left (gain y) (show 0≤4*a by positivity)
    rw [←E₀ y] at H
    linarith only [H,(abs_le.mp (sub y)).1,(abs_le.mp (sub z)).2]
  have locate (y : ℝ) (hy : Q y≤Q z) : |y-z|<W ∧ 4*a*g*|y-z|≤4*a*E+2*C := by
    have h := gap y
    have near : |y-z|<W := by
      by_contra! h'
      rw [min_eq_right h'] at h
      linarith only [h,hy,strict]
    rw [min_eq_left near.le] at h
    exact ⟨near,by nlinarith only [h,hy]⟩
  refine ⟨?_,locate⟩
  have center : z∈Icc (z-W) (z+W) := ⟨by linarith,by linarith⟩
  obtain ⟨ξ,_,small⟩ := isCompact_Icc.exists_isMinOn ⟨z,center⟩ cq.continuousOn
  refine ⟨ξ,fun y => ?_⟩
  by_cases in' : y∈Icc (z-W) (z+W)
  · exact small in'
  · refine (small center).trans (le_of_not_gt (fun lower => in' ?_))
    obtain ⟨l,r⟩ := abs_lt.mp (locate y lower.le).1
    exact ⟨by linarith,by linarith⟩
end KS.Stability
