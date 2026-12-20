import KS.Stability.FiniteIntervals.HLDyadicAmbient
open Set
namespace KS.Stability
/-- Quarter roots on a dyadic length chain, in the old physical units. -/
theorem finite_HL_dyadic_quarter (ρ r : ℝ) (hρ : 0<ρ) (hr : ρ≤r) :
    let k := (2:ℝ)^((4:ℝ)⁻¹)
    let T := (r/ρ)^((4:ℝ)⁻¹)
    1<k ∧ 1≤T ∧ ∀ i : ℕ, 1≤T*k^i ∧ ρ*(T*k^i)^4=(2:ℝ)^i*r := by
  intro k T
  have one : 1≤r/ρ := (le_div_iff₀ hρ).mpr (by simpa using hr)
  have kp : 1<k := Real.one_lt_rpow (by norm_num) (by norm_num)
  have Tp : 1≤T := Real.one_le_rpow one (by norm_num)
  have k4 : k^4=2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have T4 : T^4=r/ρ := Real.rpow_inv_natCast_pow (zero_le_one.trans one) (by decide)
  refine ⟨kp,Tp,fun i => ⟨one_le_mul_of_one_le_of_one_le Tp (one_le_pow₀ kp.le),?_⟩⟩
  rw [mul_pow,T4,pow_right_comm,k4]
  field_simp [hρ.ne']
end KS.Stability
