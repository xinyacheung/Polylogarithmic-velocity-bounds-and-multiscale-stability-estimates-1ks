import KS.Stability.FiniteIntervals.HLReentryEventualBudget
open Filter Set
namespace KS.Stability
/-- Fixed source exponent gaps put the true child restart past, both child
side radii, and the extra derivative padding inside the old shallow tube. -/
theorem finite_HL_child_ambient_powers {κ D N : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (_Np : 0≤N)
    (agegap : (1-κ/2000)*(D+2/3)<D-κ)
    (sidegap : (1-κ/2000)*(D+5/3)<D+1-κ) :
    ∀ᶠ V : ℝ in atTop,
      let r := V^(-(1/3:ℝ))
      let j := D+4/3
      let h := r^4*V^j
      let M := (r^3)⁻¹
      let σ := V^(-κ)
      let v := V^(1-κ/2000)
      let rc := v^(-(1/3:ℝ))
      1≤V ∧ 1≤v ∧ 0<rc ∧ rc^2≤1 ∧ (rc^3)⁻¹=v ∧ V^(1-κ/1000)≤v ∧
        N*v^(D+2/3)+4*rc^4≤h*σ/64 ∧ N*v^(D+5/3)+8*rc≤h*M*σ/64 := by
  let G := 64*(N+8)
  have old := (tendsto_rpow_atTop (sub_pos.mpr agegap)).eventually (eventually_ge_atTop G)
  have side := (tendsto_rpow_atTop (sub_pos.mpr sidegap)).eventually (eventually_ge_atTop G)
  filter_upwards [eventually_ge_atTop (1:ℝ),old,side] with V hV c₁ c₂
  intro r j h M σ v rc
  have vp := zero_lt_one.trans_le hV
  have v1 : 1≤v := Real.one_le_rpow hV (by linarith only [hk₁])
  have cp := zero_lt_one.trans_le v1
  have rp : 0<rc := Real.rpow_pos_of_pos cp _
  have rc1 : rc≤1 := Real.rpow_le_one_of_one_le_of_nonpos v1 (by norm_num)
  have c4 : rc^4≤1 := pow_le_one₀ rp.le rc1
  have eqh : h=V^D := by
    dsimp only [h,j,r]; rw [←Real.rpow_natCast (V^(-(1/3:ℝ))) 4,←Real.rpow_mul vp.le,←Real.rpow_add vp]; congr 1; norm_num
  have eqM : M=V := by dsimp only [M,r]; rw [←Real.rpow_natCast (V^(-(1/3:ℝ))) 3,←Real.rpow_mul vp.le]; norm_num; rw [Real.rpow_neg_one,inv_inv]
  have eqt : h*σ=V^(D-κ) := by rw [eqh]; dsimp only [σ]; rw [←Real.rpow_add vp,sub_eq_add_neg]
  have eqx : h*M*σ=V^(D+1-κ) := by
    calc
      _ = (V^D*V^(1:ℝ))*V^(-κ) := by rw [Real.rpow_one,eqh,eqM]
      _ = _ := by rw [←Real.rpow_add vp,←Real.rpow_add vp,sub_eq_add_neg]
  have funding (a b : ℝ) (cost : G≤V^(b-(1-κ/2000)*a)) : G*v^a≤V^b := by
    dsimp only [v]; rw [←Real.rpow_mul vp.le]
    exact (mul_le_mul_of_nonneg_right cost (Real.rpow_nonneg vp.le _)).trans_eq (by rw [←Real.rpow_add vp]; congr 1; ring)
  obtain ⟨ft,fx⟩ := And.intro (funding (D+2/3) (D-κ) c₁) (funding (D+5/3) (D+1-κ) c₂)
  have ph : 1≤v^(D+2/3) := Real.one_le_rpow v1 (by linarith)
  have pw : 1≤v^(D+5/3) := Real.one_le_rpow v1 (by linarith)
  refine ⟨hV,v1,rp,pow_le_one₀ rp.le rc1,?_,Real.rpow_le_rpow_of_exponent_le hV (by linarith),?_,?_⟩
  · dsimp only [rc]; rw [←Real.rpow_natCast (v^(-(1/3:ℝ))) 3,←Real.rpow_mul cp.le]; norm_num; rw [Real.rpow_neg_one,inv_inv]
  · rw [eqt]; dsimp only [G] at ft; nlinarith only [ft,ph,c4]
  · rw [eqx]; dsimp only [G] at fx; nlinarith only [fx,pw,rc1]
end KS.Stability
