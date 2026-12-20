import KS.Stability.ShockProfiles.ShootingCoordinate
open Complex Set
namespace KS.Stability
theorem shock_series_shooting_interior (ε : ℝ) (z ζ η : ℂ) (j : ℕ) (u : ℝ)
    (cap : ‖z‖ ≤ 1.01) (initial : ‖ζ‖<1/2) (unit : ‖η‖≤1)
    (mass : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n) :
    HasDerivAt (fun t => (∑' n,shockSpatialLayer ε z (ζ+((t-u:ℝ):ℂ)*η) j n 0).re)
      (∑' n,shockShotDerivative ε z ζ η j n).re u := by
  let δ := 1/2-‖ζ‖
  have pos : 0<δ := sub_pos.mpr initial
  let w := fun t : ℝ => ζ+((t-u:ℝ):ℂ)*η
  have atU : w u=ζ := by simp [w]
  have dw (t : ℝ) : HasDerivAt w η t := by
    have H := (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).sub_const u)).mul_const η).const_add ζ)
    simpa [w,Function.comp_def] using H
  have inside (t : ℝ) (ht : t∈Ioo (u-δ) (u+δ)) : ‖w t‖≤1/2 := by
    have dist : |t-u|≤δ := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    apply (norm_add_le ..).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have := mul_le_of_le_one_right (abs_nonneg (t-u)) unit
    dsimp [δ] at dist;linarith
  have H := shock_series_shooting_coordinate ε z η j w (u-δ) (u+δ) u
    ⟨by linarith,by linarith⟩ (fun t _ => dw t) inside cap unit mass
  rw [atU] at H
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u H
end KS.Stability