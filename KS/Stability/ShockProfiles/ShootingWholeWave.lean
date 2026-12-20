import KS.Stability.ShockProfiles.ShootingReflection
open Set
namespace KS.Stability
/-- Two shooting conditions suffice for a classical odd whole-line profile.
The fourth-order matching condition is supplied by the actual ODE at zero. -/
theorem shock_shooting_whole_wave (ε : ℝ) (u v w y z : ℝ→ℝ)
    (du : ∀ t,0≤t → HasDerivAt u (v t) t) (dv : ∀ t,0≤t → HasDerivAt v (w t) t)
    (dw : ∀ t,0≤t → HasDerivAt w (y t) t) (dy : ∀ t,0≤t → HasDerivAt y (z t) t)
    (ode : ∀ t,0≤t → z t+ε*w t+u t*v t=0) (u0 : u 0=0) (w0 : w 0=0) :
    let U:=shockExtend (-1) u
    let V:=shockExtend 1 v
    let W:=shockExtend (-1) w
    let Y:=shockExtend 1 y
    let Z:=shockExtend (-1) z
    ∀ x,U (-x)= -U x ∧ HasDerivAt U (V x) x ∧ HasDerivAt V (W x) x ∧
      HasDerivAt W (Y x) x ∧ HasDerivAt Y (Z x) x ∧ Z x+ε*W x+U x*V x=0 := by
  intro U V W Y Z x
  have z0 : z 0=0 := by simpa [u0,w0] using ode 0 le_rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rcases lt_trichotomy x 0 with h|rfl|h
    · simp [U,shockExtend,h,not_lt.mpr h.le]
    · simp [U,shockExtend,u0]
    · simp [U,shockExtend,h,not_lt.mpr h.le]
  · simpa [U,V] using shock_extend_deriv (-1) u v du (by simp [u0]) (by simp) x
  · simpa [V,W] using shock_extend_deriv 1 v w dv (by simp) (by simp [w0]) x
  · simpa [W,Y] using shock_extend_deriv (-1) w y dw (by simp [w0]) (by simp) x
  · simpa [Y,Z] using shock_extend_deriv 1 y z dy (by simp) (by simp [z0]) x
  · by_cases hx : x<0
    · simp [Z,W,U,V,shockExtend,hx];linarith only [ode (-x) (by linarith)]
    · simpa [Z,W,U,V,shockExtend,hx] using ode x (le_of_not_gt hx)

end KS.Stability