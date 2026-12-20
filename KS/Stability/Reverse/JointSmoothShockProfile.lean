import KS.Stability.ShockProfiles.ShootingActualWholeProfile
namespace KS.Stability

/-- Bootstrap the actual whole-line fourth order matching, at the same
positive viscosity and including its reflection point. -/
theorem reverse_joint_smooth_shock_profile (ε : ℝ) (U V W Y Z : ℝ→ℝ)
    (jets : ∀ x,HasDerivAt U (V x) x ∧ HasDerivAt V (W x) x ∧
      HasDerivAt W (Y x) x ∧ HasDerivAt Y (Z x) x ∧ Z x+ε*W x+U x*V x=0) :
    ∀ n : ℕ,ContDiff ℝ n U ∧ ContDiff ℝ n V ∧ ContDiff ℝ n W ∧ ContDiff ℝ n Y := by
  have du : deriv U=V := funext (fun x=>(jets x).1.deriv)
  have dv : deriv V=W := funext (fun x=>(jets x).2.1.deriv)
  have dw : deriv W=Y := funext (fun x=>(jets x).2.2.1.deriv)
  have dy : deriv Y=Z := funext (fun x=>(jets x).2.2.2.1.deriv)
  have ez : Z=fun x=> -(ε*W x+U x*V x) := funext fun x=>by linarith only [(jets x).2.2.2.2]
  have ud : Differentiable ℝ U:=fun x=>(jets x).1.differentiableAt
  have vd : Differentiable ℝ V:=fun x=>(jets x).2.1.differentiableAt
  have wd : Differentiable ℝ W:=fun x=>(jets x).2.2.1.differentiableAt
  have yd : Differentiable ℝ Y:=fun x=>(jets x).2.2.2.1.differentiableAt
  intro n
  induction n with
  | zero => exact ⟨contDiff_zero.mpr ud.continuous,contDiff_zero.mpr vd.continuous,
      contDiff_zero.mpr wd.continuous,contDiff_zero.mpr yd.continuous⟩
  | succ n ih =>
    obtain ⟨u,v,w,y⟩:=ih
    have z : ContDiff ℝ n Z:=by rw [ez];exact ((contDiff_const.mul w).add (u.mul v)).neg
    have up (f f' : ℝ→ℝ) (dif : Differentiable ℝ f) (eq : deriv f=f') (C : ContDiff ℝ n f') :
        ContDiff ℝ (n+1 : ℕ) f := by
      rw [Nat.cast_add_one,contDiff_succ_iff_deriv,eq]
      exact ⟨dif,by simp,C⟩
    exact ⟨up U V ud du v,up V W vd dv w,up W Y wd dw y,up Y Z yd dy z⟩

end KS.Stability
