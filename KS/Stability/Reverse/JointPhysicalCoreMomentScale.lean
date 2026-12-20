import KS.Stability.Reverse.JointGrowingCoreTail
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KS.Stability

/-- Spatial rescaling of a true physical coefficient on its full growing core.
The p-th moment costs k^(m-p-1); the diameter introduces no other factor. -/
theorem reverse_joint_physical_core_moment_scale {κ : ℝ} (hk : 0<κ) (p m : ℕ) :
    ∃ B : ℝ,0≤B ∧ ∀ (k H δ C ξ : ℝ),0<k → 0≤H → 0≤δ → 0≤C →
      ∀ (W : ℝ → ℝ),Continuous W →
      let l := ξ-H/k
      let u := ξ+H/k
      (∀ x∈Icc l u,W x≤C*k^m*(Real.exp (-(κ*|k*(x-ξ)|))+δ)^2) →
      k^(p+1)*(∫ x in l..u,W x*|x-ξ|^p)≤C*k^m*(B+4*H^(p+1)*δ^2) := by
  obtain ⟨B,hB,T⟩ := reverse_joint_growing_core_tail hk p
  refine ⟨B,hB,?_⟩
  intro k H δ C ξ kp hp dp cp W cw l u bound
  let f := fun y : ℝ => |y|^p*(Real.exp (-(κ*|y|))+δ)^2
  have cf : Continuous f := (continuous_abs.pow p).mul (((Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg).add continuous_const).pow 2)
  have lr : l≤u := by dsimp only [l,u]; linarith only [div_nonneg hp kp.le]
  have ix : IntervalIntegrable (fun x => W x*|x-ξ|^p) volume l u := (cw.mul (((continuous_id.sub continuous_const).abs).pow p)).intervalIntegrable (μ:=volume) l u
  have ix' := ix.const_mul (k^p)
  have iy : IntervalIntegrable (fun x => f (k*x+ -(k*ξ))) volume l u := (cf.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable (μ:=volume) l u
  have P := intervalIntegral.integral_mono_on lr ix' (iy.const_mul (C*k^m)) (fun x hx => ?_)
  · change (∫ x in l..u,k^p*(W x*|x-ξ|^p))≤∫ x in l..u,C*k^m*f (k*x+ -(k*ξ)) at P
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add f kp.ne' (-(k*ξ))] at P
    have e₁ : k*l+ -(k*ξ)= -H := by dsimp [l]; field_simp; ring
    have e₂ : k*u+ -(k*ξ)= H := by dsimp [u]; field_simp; ring
    rw [e₁,e₂,smul_eq_mul] at P
    have E := mul_le_mul_of_nonneg_left P kp.le
    have eqR : k*(C*k^m*(k⁻¹*(∫ y in (-H)..H,f y)))=C*k^m*(∫ y in (-H)..H,f y) := by field_simp
    rw [eqR] at E
    have F := mul_le_mul_of_nonneg_left (T H δ hp dp) (mul_nonneg cp (pow_nonneg kp.le m))
    rw [pow_succ]
    change C*k^m*(∫ y in (-H)..H,f y)≤_ at F
    linarith only [E,F]
  · change k^p*(W x*|x-ξ|^p)≤C*k^m*f (k*x+ -(k*ξ))
    have D := mul_le_mul_of_nonneg_right (bound x hx) (mul_nonneg (pow_nonneg kp.le p) (pow_nonneg (abs_nonneg (x-ξ)) p))
    dsimp only [f]
    rw [show k*x+ -(k*ξ)=k*(x-ξ) by ring,abs_mul,abs_of_pos kp,mul_pow]
    rw [abs_mul,abs_of_pos kp] at D
    linarith only [D]
end KS.Stability
