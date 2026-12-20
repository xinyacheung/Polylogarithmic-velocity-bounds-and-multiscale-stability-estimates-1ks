import KS.Stability.Reverse.JointCoreDistanceTraces
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KS.Stability

/-- Full-line homogeneous H² tests may have nonzero affine tail modes.
Their values and slopes at any point are controlled by both free central traces. -/
theorem reverse_joint_full_free_traces (F : ℝ → ℝ)
    (ac : ∀ l u,AbsolutelyContinuousOnInterval F l u)
    (ad : ∀ l u,AbsolutelyContinuousOnInterval (deriv F) l u)
    (iq : Integrable (fun x => (deriv (deriv F) x)^2)) :
    let E := ∫ x,(deriv (deriv F) x)^2
    let N := (F 0)^2+(deriv F 0)^2+E
    ∀ x,(F x)^2+(deriv F x)^2≤8*(1+|x|^3)*N := by
  intro E N x
  let l := min x 0
  let u := max x 0
  have lu : l≤u := (min_le_left x 0).trans (le_max_left x 0)
  have c := reverse_joint_core_distance_traces F (show 0∈Icc l u from ⟨min_le_right ..,le_max_right ..⟩) (ac l u) (ad l u) iq.intervalIntegrable x ⟨min_le_left ..,le_max_left ..⟩
  let e := ∫ y in l..u,(deriv (deriv F) y)^2
  have eE : e≤E := by
    dsimp only [e,E]; rw [intervalIntegral.integral_of_le lu]
    exact setIntegral_le_integral iq (ae_of_all _ (fun _ => sq_nonneg _))
  have ep : 0≤E := integral_nonneg (fun _ => sq_nonneg _)
  change (deriv F x)^2≤2*(deriv F 0)^2+2*|x-0| *e ∧ (F x)^2≤3*(F 0)^2+6*|x-0|^2*(deriv F 0)^2+6*|x-0|^3*e at c
  rw [sub_zero] at c
  have R₁ : |x|≤1+|x|^3 := by
    by_cases h : |x|≤1
    · linarith only [h,pow_nonneg (abs_nonneg x) 3]
    · have h₃ := pow_le_pow_right₀ (le_of_not_ge h) (by decide : 1≤3)
      simp only [pow_one] at h₃; linarith only [h₃]
  have R₂ : |x|^2≤1+|x|^3 := by
    by_cases h : |x|≤1
    · have h₂ := pow_le_pow_left₀ (abs_nonneg _) h 2
      simp only [one_pow] at h₂; linarith only [h₂,pow_nonneg (abs_nonneg x) 3]
    · linarith only [pow_le_pow_right₀ (le_of_not_ge h) (by decide : 2≤3)]
  dsimp only [N]
  nlinarith only [c.1,c.2,mul_le_mul_of_nonneg_left eE (abs_nonneg x),mul_le_mul_of_nonneg_left eE (pow_nonneg (abs_nonneg x) 3),
    mul_le_mul_of_nonneg_right R₁ ep,mul_le_mul_of_nonneg_right R₂ (sq_nonneg (deriv F 0)),
    sq_nonneg (F 0),sq_nonneg (deriv F 0),ep,
    mul_nonneg (pow_nonneg (abs_nonneg x) 3) (sq_nonneg (F 0)),
    mul_nonneg (pow_nonneg (abs_nonneg x) 3) (sq_nonneg (deriv F 0))]
end KS.Stability
