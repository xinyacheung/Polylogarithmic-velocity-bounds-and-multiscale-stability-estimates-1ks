import KS.Stability.ShockProfiles.ShootingNewtonRoot
import KS.Stability.ShockProfiles.ShootingInterior
open Complex Metric Set
namespace KS.Stability
noncomputable def shotArg (p : ℝ×ℝ) : ℂ := ⟨p.1,-p.2⟩
noncomputable def shotFull (ε : ℝ) (z : ℂ) (j : ℕ) (p : ℝ×ℝ) :=
  (∑' n,shockSpatialLayer ε z (shotArg p) j n 0).re
noncomputable def shotDir (axis : Bool) : ℂ := if axis then 1 else -I
noncomputable def shotJac (ε : ℝ) (z : ℂ) (j : ℕ) (axis : Bool) (p : ℝ×ℝ) :=
  (∑' n,shockShotDerivative ε z (shotArg p) (shotDir axis) j n).re
theorem shot_axis_deriv (ε : ℝ) (z : ℂ) (j : ℕ) (axis : Bool) (p : ℝ×ℝ)
    (cap : ‖z‖≤1.01) (initial : ‖shotArg p‖<1/2)
    (mass : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n) :
    HasDerivAt (fun t=>shotFull ε z j (if axis then (t,p.2) else (p.1,t)))
      (shotJac ε z j axis p) (if axis then p.1 else p.2) := by
  let u := if axis then p.1 else p.2
  have unit : ‖shotDir axis‖≤1 := by cases axis <;> simp [shotDir]
  have H := shock_series_shooting_interior ε z (shotArg p) (shotDir axis) j u cap initial unit mass
  have id (t : ℝ) : shotArg p+((t-u:ℝ):ℂ)*shotDir axis =
      shotArg (if axis then (t,p.2) else (p.1,t)) := by
    cases axis <;> apply Complex.ext <;> simp [u,shotArg,shotDir]; ring
  simpa only [id,shotFull,shotJac] using H
theorem shot_physical_root (ε : ℝ) (z : ℂ) (cap : ‖z‖≤1.01)
    (mass : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n)
    (c : ℝ×ℝ) {R : ℝ} (rp : 0≤R) (disc : ∀ p∈closedBall c R,‖shotArg p‖<1/2)
    (f : |shotFull ε z 0 c-1|≤R/4) (g : |shotFull ε z 2 c|≤R/4)
    (J : ∀ p∈closedBall c R,∀ axis : Bool,
      |shotJac ε z 0 axis p-(if axis then 2.33 else 0.196)|≤0.051 ∧
      |shotJac ε z 2 axis p-(if axis then -0.187 else 1.425)|≤0.051) :
    ∃ p∈closedBall c R,shotFull ε z 0 p=1 ∧ shotFull ε z 2 p=0 := by
  obtain ⟨p,hp,H,K⟩:=shot_newton_box_root (fun p=>shotFull ε z 0 p-1) (shotFull ε z 2)
    c rp f g (by
      intro p hp a
      exact ⟨_,_,(shot_axis_deriv ε z 0 a p cap (disc p hp) mass).sub_const 1,
        shot_axis_deriv ε z 2 a p cap (disc p hp) mass,J p hp a⟩)
  exact ⟨p,hp,sub_eq_zero.mp H,K⟩
end KS.Stability
