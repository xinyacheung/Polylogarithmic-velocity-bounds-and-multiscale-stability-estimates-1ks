import KS.Stability.DeepWings.ActualForesightConcave
open Set
namespace KS.Stability

/-- Both orientations of the finite value on a localized nodal segment.
The finite birth interval is unchanged by the change of receiver coordinates. -/
theorem reverse_joint_oriented_free_value (H : ℝ → ℝ)
    {a b T x s d : ℝ} (ab : a≤b) (tp : 0<T) (ss : s^2=1)
    (ct : ContinuousOn H (Icc a b)) :
    ConcaveOn ℝ (Icc 0 d) (fun z => finiteProtectedHLValue H a b T (x+s*z)-z^2/(2*T)) := by
  let G := finiteProtectedHLValue H a b T
  have cf := actual_deep_wing_finite_foresight_concave ab tp ct
  refine ⟨convex_Icc 0 d,?_⟩
  intro i hi j hj θ η θp ηp add
  let z := θ*i+η*j
  have h := cf.2 (mem_univ (x+s*i)) (mem_univ (x+s*j)) θp ηp add
  simp only [smul_eq_mul] at h ⊢
  have zc : θ*(x+s*i)+η*(x+s*j)=x+s*z := by
    dsimp [z]
    linear_combination x*add
  rw [zc] at h
  change θ*(G (x+s*i)-(x+s*i)^2/(2*T))+η*(G (x+s*j)-(x+s*j)^2/(2*T))
      ≤G (x+s*z)-(x+s*z)^2/(2*T) at h
  change θ*(G (x+s*i)-i^2/(2*T))+η*(G (x+s*j)-j^2/(2*T))≤G (x+s*z)-z^2/(2*T)
  have ex (u : ℝ) : (x+s*u)^2/(2*T)=u^2/(2*T)+(x^2+2*x*s*u)/(2*T) := by
    field_simp
    linear_combination u^2*ss
  rw [ex i,ex j,ex z] at h
  have affine : θ*((x^2+2*x*s*i)/(2*T))+η*((x^2+2*x*s*j)/(2*T))
      =(x^2+2*x*s*z)/(2*T) := by
    dsimp only [z]
    field_simp
    linear_combination x^2*add
  linarith only [h,affine]

end KS.Stability
