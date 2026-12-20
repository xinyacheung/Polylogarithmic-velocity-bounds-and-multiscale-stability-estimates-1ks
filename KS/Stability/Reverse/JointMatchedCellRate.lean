import KS.Stability.Reverse.JointActualMatchedCell
open Filter
namespace KS.Stability

private theorem matched_lower_power {p E C : ℝ} (hp : p<E) (hc : 0≤C) :
    ∀ᶠ M : ℝ in atTop,C*M^p≤M^E/2048 := by
  have sm := (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).eventually_lt_const
    (by positivity : 0<1/(2048*(C+1)))
  filter_upwards [sm,eventually_gt_atTop (0:ℝ)] with M small mp
  have ep := Real.rpow_pos_of_pos mp E
  have n := (lt_div_iff₀ (by positivity : 0<2048*(C+1))).mp small
  have prod : M^p=M^(-(E-p))*M^E := by rw [←Real.rpow_add mp]; congr 1;ring
  have out := mul_le_mul_of_nonneg_right n.le ep.le
  have pos := mul_nonneg (Real.rpow_nonneg mp.le (-(E-p))) ep.le
  rw [prod]; linarith only [out,pos]

/-- Every weak-shoulder, reference, ancestor, and true-foot price in the
actual matched cell fits under the same deep receiving geometry. -/
theorem reverse_joint_matched_cell_rate {α κ c d low η ε B B₂ B₀ Bw Q F : ℝ}
    (a₀ : 0≤α) (e₀ : 0<4/3-α-2*κ) (wg : α+2*κ<4*c/3)
    (fg : α+2*κ+4*c<d) (ag : 2*κ<α) (c₁ : c≤1)
    (lp : 0<low) (hp : 0<η) (ep : 0<ε) (b : 0≤B) (b₂ : 0≤B₂) (b₀ : 0≤B₀) (bw : 0≤Bw) (fp : 0≤F) :
    ∃ m : ℝ,1≤m ∧ ∀ M≥m,
    let K := M^(1-c)
    let W := 1+2*B₂*K^(2/3:ℝ)
    let P := B₀*K^(4/3:ℝ)/2
    ((P+(W/2)^2/η+(2*ε)*(Bw*K^(4/3:ℝ)+(Bw*K^(2/3:ℝ)/2)^2))/low+B*M^(4/3+4*c-d)+1+
      34*(1+ε⁻¹)*(Q+1)^2*M^(4/3-2*α)+M^(4/3-α-2*κ)/256+F*M^(-2/3-α))≤M^(4/3-α-2*κ)/128 := by
  let E := 4/3-α-2*κ
  let A := (B₀/2+(1/2+B₂)^2/η+(2*ε)*(Bw+(Bw/2)^2))/low
  have ap : 0≤A := by dsimp only [A];positivity
  have h₀ := matched_lower_power (E:=E) (p:=(1-c)*(4/3)) (C:=A) (by dsimp only [E];linarith) ap
  have h₁ := matched_lower_power (E:=E) (p:=4/3+4*c-d) (by dsimp only [E];linarith) b
  have h₂ := matched_lower_power (E:=E) (p:=0) e₀ (show (0:ℝ)≤1 by norm_num)
  have h₃ := matched_lower_power (E:=E) (p:=4/3-2*α) (C:=34*(1+ε⁻¹)*(Q+1)^2) (by dsimp only [E];linarith) (by positivity)
  have h₄ := matched_lower_power (E:=E) (p:= -2/3-α) (by dsimp only [E];linarith only [a₀,e₀]) fp
  obtain ⟨m,cut⟩ := eventually_atTop.1 (h₀.and (h₁.and (h₂.and (h₃.and h₄))))
  refine ⟨max 1 m,le_max_left _ _,?_⟩
  intro M hm K W P
  have M₁ := (le_max_left 1 m).trans hm
  have mp := zero_lt_one.trans_le M₁
  obtain ⟨z₀,z₁,z₂,z₃,z₄⟩ := cut M ((le_max_right _ _).trans hm)
  simp only [Real.rpow_zero,mul_one] at z₂
  let X := K^(2/3:ℝ)
  let Y := K^(4/3:ℝ)
  have K₁ : 1≤K := Real.one_le_rpow M₁ (by linarith)
  have X₁ : 1≤X := Real.one_le_rpow K₁ (by norm_num)
  have pos := zero_lt_one.trans_le K₁
  have xy : X^2=Y := by dsimp only [X,Y];rw [←Real.rpow_mul_natCast pos.le];congr 1;norm_num
  have yy : Y=M^((1-c)*(4/3)) := (Real.rpow_mul mp.le _ _).symm
  have wx : W/2≤(1/2+B₂)*X := by dsimp only [W];change (1+2*B₂*X)/2≤_;linarith only [X₁]
  have wp : 0≤W/2 := by dsimp only [W];positivity
  have wh := pow_le_pow_left₀ wp wx 2
  rw [mul_pow,xy] at wh
  have sq : (Bw*X/2)^2=(Bw/2)^2*Y := by rw [←xy];ring
  have rate : (P+(W/2)^2/η+(2*ε)*(Bw*Y+(Bw*X/2)^2))/low≤A*Y := by
    rw [sq,div_le_iff₀ lp]
    dsimp only [A,P]
    change B₀*Y/2+(W/2)^2/η+2*ε*(Bw*Y+(Bw/2)^2*Y)≤_
    have id : (B₀/2+(1/2+B₂)^2/η+(2*ε)*(Bw+(Bw/2)^2))/low*Y*low=(B₀/2+(1/2+B₂)^2/η+(2*ε)*(Bw+(Bw/2)^2))*Y := by field_simp
    rw [id]
    calc
      _ ≤ B₀*Y/2+((1/2+B₂)^2*Y)/η+2*ε*(Bw*Y+(Bw/2)^2*Y) := add_le_add_left (add_le_add_right (div_le_div_of_nonneg_right wh hp.le) _) _
      _ = _ := by ring
  rw [←yy] at z₀
  change _ ≤ M^E/128
  change (P+(W/2)^2/η+(2*ε)*(Bw*Y+(Bw*X/2)^2))/low+B*M^(4/3+4*c-d)+1+34*(1+ε⁻¹)*(Q+1)^2*M^(4/3-2*α)+M^E/256+F*M^(-2/3-α)≤_
  linarith only [rate,z₀,z₁,z₂,z₃,z₄,Real.rpow_nonneg mp.le E]
end KS.Stability






