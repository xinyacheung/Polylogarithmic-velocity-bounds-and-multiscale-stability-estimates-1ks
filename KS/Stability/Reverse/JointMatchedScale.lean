import KS.Stability.Estimates.ReferencePhysicalScales
namespace KS.Stability

/-- At every admissible local shock amplitude k³≥K, sampling and the true
second-order piece have uniform powers of the mother amplitude M. -/
theorem reverse_joint_matched_scale {M c d k : ℝ} (hm : 1≤M) (hc : 0≤c) (hd : 0≤d) (hk : 0<k)
    (floor : M^(1-c)≤k^3) :
    let K := M^(1-c)
    let r := M^(-1/3+d)
    M/K*r⁻¹/k ≤ M^(4*c/3-d) ∧ k⁻¹^2≤M^(-2*(1-c)/3) := by
  intro K r
  have mp := zero_lt_one.trans_le hm
  let a := (1-c)/3
  have ap := Real.rpow_pos_of_pos mp a
  have eq : (M^a)^3 = M^(1-c) := by
    rw [←Real.rpow_natCast (M^a) 3,←Real.rpow_mul mp.le]
    congr 1; dsimp only [a]; norm_num
  have ak : M^a≤k := le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) hk.le (eq ▸ floor)
  have scales := (reference_physical_scales M c d hm hc hd 1 (by decide)).2.2.2.2.1
  change M/K*r⁻¹=M^(1/3+c)*M^(-d) at scales
  constructor
  · rw [scales]
    calc
      _ ≤ (M^(1/3+c)*M^(-d))/M^a := div_le_div_of_nonneg_left (by positivity) ap ak
      _ = _ := by rw [←Real.rpow_add mp,←Real.rpow_sub mp]; congr 1; dsimp only [a]; ring
  · calc
      _ ≤ ((M^a)⁻¹)^2 := pow_le_pow_left₀ (inv_nonneg.mpr hk.le) (inv_anti₀ ap ak) 2
      _ = _ := by
        rw [←Real.rpow_neg mp.le,←Real.rpow_natCast (M^(-a)) 2,←Real.rpow_mul mp.le]
        congr 1; dsimp only [a]; norm_num; ring
end KS.Stability
