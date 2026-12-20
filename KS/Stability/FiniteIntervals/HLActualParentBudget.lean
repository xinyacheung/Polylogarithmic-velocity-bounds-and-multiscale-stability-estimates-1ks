import KS.Stability.FiniteIntervals.HLActualShallowBudget
namespace KS.Stability
/-- Fixed power choice pays the actual twenty-width parent-consumer budget
uniformly at all centers and births within the shallow target tube. -/
theorem finite_HL_actual_parent_budget {V κ J A B ρ h Q Δ a b x x₀ : ℝ}
    (hV : 1≤V) (hk : 0<κ) (hk₁ : κ≤1) (hJ : 0≤J) (_A0 : 0≤A) (B0 : 0≤B)
    (hr : 0<ρ) (hr₁ : ρ≤1) (hh : 0<h) (hQ : 1≤Q/ρ) (ab : a≤b)
    (eps : ρ^2=V^(-(2/3:ℝ))) (age : h/ρ^4=V^J) (outer : Q/ρ=V^(J-κ/4)) :
    let M := (ρ^3)⁻¹
    let σ := V^(-κ)
    let L := V^(κ/20)
    let K := B/ρ^4+B/ρ^6+M^2/2
    let D := (5+4*B)*(h*M^2*σ)
    let U := max A (5+4*B)
    let P := 20^(6/25:ℝ)*(5*U+1+(3*J/Real.log 2)*(1+2*U))
    Δ≤h*M^2*σ → b-a≤h*σ → |x-x₀|≤h*M*σ →
      Δ+2*K*(b-a)+2*M*|x-x₀|+(x-x₀)^2/(2*h)≤D ∧
      ρ^3*(4*D/Q+Q/h+|x-x₀|/h)+(Real.log (Q/ρ)/Real.log 2)*((1+2*A)*ρ^2)≤P*(20*L)^(-(6/25:ℝ)) := by
  intro M σ L K D U P shallow history xcap
  have vp := zero_lt_one.trans_le hV
  have s0 : 0≤σ := Real.rpow_nonneg vp.le _
  have s1 : σ≤1 := Real.rpow_le_one_of_one_le_of_nonpos hV (neg_nonpos.mpr hk.le)
  obtain ⟨inc,disp⟩ := finite_HL_actual_shallow_budget hr hr₁ hh B0 s0 s1 ab shallow history xcap
  refine ⟨inc,?_⟩
  have lp : 0<L := Real.rpow_pos_of_pos vp _
  have U1 : 1≤U := (show 1≤5+4*B by linarith only [B0]).trans (le_max_right ..)
  have U0 := zero_le_one.trans U1
  have gap : ρ^2*D≤U*V^(J-κ) := by
    have eq : ρ^2*D=(5+4*B)*((h/ρ^4)*σ) := by dsimp [D,M]; field_simp [hr.ne']
    rw [eq,age,show V^J*σ=V^(J-κ) by dsimp only [σ]; rw [←Real.rpow_add vp]; congr 1]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg vp.le _)
  have dcap : ρ^3*(|x-x₀|/h)≤U*V^(-κ) := disp.trans (le_mul_of_one_le_left s0 U1)
  have cost := finite_HL_physical_large_scale_loss V κ J U ρ D Q h x x₀ hV hk hk₁ hJ U0 hr eps age outer gap dcap
  have logpos : 0≤Real.log (Q/ρ)/Real.log 2 := div_nonneg (Real.log_nonneg hQ) (Real.log_nonneg (by norm_num))
  have Ubig : A≤U := le_max_left ..
  have noise := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show 1+2*A≤1+2*U by linarith only [Ubig]) (sq_nonneg ρ)) logpos
  dsimp only [P]; rw [finite_HL_twenty_large_scale lp]
  exact (add_le_add_right noise _).trans cost
end KS.Stability
