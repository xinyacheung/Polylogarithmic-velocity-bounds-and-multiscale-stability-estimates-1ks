import KS.Stability.FiniteIntervals.HLPhysicalLargeScaleLoss
open Set
namespace KS.Stability
/-- Fixed first-layer physical parameters pay both positive gradient costs.
This estimate is not asserted on later renormalized re-entry scales. -/
theorem finite_HL_first_parameter_prices {V κ : ℝ} (hV : 1≤V) (hk : 0<κ) (hk₁ : κ≤1) :
    let r := V^(-(1/3:ℝ))
    let L := V^(κ/20)
    let ν := (L^3)⁻¹
    let η := r^2/L
    let γ := L^(-(6/25:ℝ))
    0<r ∧ r^2≤1 ∧ 1≤L ∧ r^2*L≤γ ∧ (r^2)^2≤γ ∧
      ∀ J : ℝ,(2*ν+η)*(16*J*L)^2≤3*(16*J)^2*γ := by
  intro r L ν η γ
  have vp := zero_lt_one.trans_le hV
  have rp : 0<r := Real.rpow_pos_of_pos vp _
  have l1 : 1≤L := Real.one_le_rpow hV (by positivity)
  have lp := zero_lt_one.trans_le l1
  have sq : r^2=V^(-(2/3:ℝ)) := by
    dsimp [r]; rw [←Real.rpow_natCast (V^(-(1/3:ℝ))) 2,←Real.rpow_mul vp.le]; norm_num
  have r1 : r^2≤1 := by rw [sq]; exact Real.rpow_le_one_of_one_le_of_nonpos hV (by norm_num)
  have γeq : γ=V^(-(3*κ/250)) := by dsimp [γ,L]; rw [←Real.rpow_mul vp.le]; congr 1; ring
  have anti : r^2*L≤γ := by
    rw [sq,γeq]; dsimp [L]; rw [←Real.rpow_add vp]
    exact Real.rpow_le_rpow_of_exponent_le hV (by linarith only [hk₁])
  have quart : (r^2)^2≤γ := (show (r^2)^2≤r^2*L by
    nlinarith only [mul_le_mul_of_nonneg_left (r1.trans l1) (sq_nonneg r)]).trans anti
  refine ⟨rp,r1,l1,anti,quart,?_⟩
  intro J
  have inv : 1/L≤γ := by rw [one_div,←Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le l1 (by norm_num)
  have id : (2*ν+η)*(16*J*L)^2=(16*J)^2*(2*(1/L)+r^2*L) := by dsimp [ν,η]; field_simp [lp.ne']
  rw [id]
  nlinarith only [mul_le_mul_of_nonneg_left (show 2*(1/L)+r^2*L≤3*γ by linarith only [anti,inv]) (sq_nonneg (16*J))]
end KS.Stability
