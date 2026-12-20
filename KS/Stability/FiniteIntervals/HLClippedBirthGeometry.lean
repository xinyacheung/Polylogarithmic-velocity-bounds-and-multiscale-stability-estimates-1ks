import KS.Stability.FiniteIntervals.HLClippedReserve
open Set
namespace KS.Stability
/-- Uniform geometry and explicit large-scale loss for all birth points
of one receiving slab. Only its centered physical width enters the premises. -/
theorem finite_HL_clipped_birth_geometry {V κ J A B ρ h Q Δ s b c x₀ u v : ℝ}
    (hV : 1≤V) (hk : 0<κ) (hk₁ : κ≤1) (hJ : 0≤J) (A0 : 0≤A) (B0 : 0≤B)
    (hr : 0<ρ) (hr₁ : ρ≤1) (hh : 0<h) (hQ : 1≤Q/ρ) (sb : s≤b)
    (eps : ρ^2=V^(-(2/3:ℝ))) (age : h/ρ^4=V^J) (outer : Q/ρ=V^(J-κ/4)) :
    let M := (ρ^3)⁻¹
    let σ := V^(-κ)
    let L := V^(κ/20)
    let W := ρ*L
    let K := B/ρ^4+B/ρ^6+M^2/2
    let D := (5+4*B)*(h*M^2*σ)
    let U := max A (5+4*B)
    let P₀ := 20^(6/25:ℝ)*(5*U+1+(3*J/Real.log 2)*(1+2*U))
    let δ := V^(-κ/8)
    let P := P₀+(16*J/(κ*Real.log 2))*(1+2*A)*20^(6/25:ℝ)
    let wall := 3*Q/δ+2*Q
    Δ≤h*M^2*σ → b-s≤h*σ → |c-x₀|+10*W≤h*M*σ → u+wall<c-10*W → c+10*W<v-wall →
      ∀ z∈Icc (-10*L) (10*L),
        let x := c+ρ*z
        x∈Ioo (u+wall) (v-wall) ∧
        Δ+2*K*(b-s)+2*M*|x-x₀|+(x-x₀)^2/(2*h)≤D ∧
        ρ^3*(4*D/Q+Q/h+|x-x₀|/h)+(Real.log (Q/ρ)/Real.log 2)*((1+2*A)*δ)≤P*(20*L)^(-(6/25:ℝ)) := by
  intro M σ L W K D U P₀ δ P wall shallow history dist left right z hz x
  have shift : |ρ*z|≤10*W := by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith only [hz.1],hz.2⟩) hr.le).trans_eq (by dsimp [W]; ring)
  have xc : |x-x₀|≤h*M*σ := by
    rw [show x-x₀=(c-x₀)+ρ*z by dsimp [x]; ring]
    exact (abs_add_le ..).trans ((add_le_add_right shift _).trans dist)
  have inside : x∈Ioo (u+wall) (v-wall) := by
    dsimp only [x]; exact ⟨by linarith only [left,(abs_le.mp shift).1],by linarith only [right,(abs_le.mp shift).2]⟩
  obtain ⟨loss,price⟩ := finite_HL_actual_parent_budget hV hk hk₁ hJ A0 B0 hr hr₁ hh hQ sb eps age outer shallow history xc
  refine ⟨inside,loss,?_⟩
  let G := ρ^3*(4*D/Q+Q/h+|x-x₀|/h)
  let F := (16*J/(κ*Real.log 2))*(1+2*A)
  have old0 : 0≤(Real.log (Q/ρ)/Real.log 2)*((1+2*A)*ρ^2) :=
    mul_nonneg (div_nonneg (Real.log_nonneg hQ) (Real.log_nonneg (by norm_num))) (mul_nonneg (by linarith) (sq_nonneg _))
  change G+_≤P₀*(20*L)^(-(6/25:ℝ)) at price
  have g : G≤P₀*(20*L)^(-(6/25:ℝ)) := by linarith only [price,old0]
  have clip := (finite_HL_clipped_reserve hV hk hk₁ hJ hr hh eps age outer (rfl : L=V^(κ/20))).2.2.2.2
  have newprice := mul_le_mul_of_nonneg_right clip (show 0≤1+2*A by linarith)
  change (Real.log (Q/ρ)/Real.log 2)*δ*(1+2*A)≤16*J/(κ*Real.log 2)*L^(-(6/25:ℝ))*(1+2*A) at newprice
  have lp : 0<L := Real.rpow_pos_of_pos (zero_lt_one.trans_le hV) _
  have re : 20^(6/25:ℝ)*(20*L)^(-(6/25:ℝ))=L^(-(6/25:ℝ)) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤20) lp.le,←mul_assoc,←Real.rpow_add (by norm_num : (0:ℝ)<20)]
    norm_num
  change G+_≤P*(20*L)^(-(6/25:ℝ))
  dsimp only [P]; rw [add_mul P₀,mul_assoc _ (20^(6/25:ℝ)),re]
  linarith only [g,newprice]
end KS.Stability