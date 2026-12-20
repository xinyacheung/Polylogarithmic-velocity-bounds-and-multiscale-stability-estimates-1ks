import KS.Stability.SeparatedScales.ReceiverStrongShoulders
open Set Filter
namespace KS.Stability

theorem separated_scale_receiver_shoulder_powers {c s : ℝ} (hc : 0≤c) (sp : 0<s) (gain : 7*c/3≤s) :
    ∀ᶠ M : ℝ in atTop,let e:=M^(1/3:ℝ)
    let θ:=M^(-s)
    let K:=M^(1-c)
    let ℓ:=M^(-1/3+s)
    1≤M ∧ 0<e ∧ e^3=M ∧ 0<θ ∧ θ≤1 ∧ 16*(θ^4/e)≤ℓ ∧
    M^(-30*s)=θ^30 ∧ M^(4/3-s)≤K^(4/3:ℝ) ∧
    ∀ i : ℕ,1 ≤ i → i ≤ 4 → e^(i+3)*θ≤K^(1+(i:ℝ)/3) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop (show 0<5*s by positivity)).eventually (eventually_ge_atTop (16:ℝ))] with M hm size
  intro e θ K ℓ
  have vp:=zero_lt_one.trans_le hm
  have ep : 0<e:=Real.rpow_pos_of_pos vp _
  have tp : 0<θ:=Real.rpow_pos_of_pos vp _
  have t1 : θ≤1:=Real.rpow_le_one_of_one_le_of_nonpos hm (neg_nonpos.mpr sp.le)
  have cube : e^3=M:=by dsimp only [e];rw [←Real.rpow_natCast _ 3,←Real.rpow_mul vp.le];norm_num
  have num : 16*(θ^4/e)≤ℓ:=by
    have H:=mul_le_mul_of_nonneg_right size (Real.rpow_nonneg vp.le (-4*s-1/3))
    rw [←Real.rpow_add vp] at H
    have d0 : θ^4/e=M^(-4*s-1/3):=by
      dsimp only [θ,e];rw [←Real.rpow_natCast _ 4,←Real.rpow_mul vp.le,←Real.rpow_sub vp];congr 1;norm_num;ring
    dsimp only [ℓ];rw [d0];convert H using 1; congr 1; ring
  have p30 : M^(-30*s)=θ^30:=by dsimp only [θ];rw [←Real.rpow_natCast _ 30,←Real.rpow_mul vp.le];congr 1;norm_num;ring
  have first : M^(4/3-s)≤K^(4/3:ℝ):=by
    dsimp only [K];rw [←Real.rpow_mul vp.le];apply Real.rpow_le_rpow_of_exponent_le hm;linarith only [gain,hc]
  refine ⟨hm,ep,cube,tp,t1,num,p30,first,?_⟩
  intro i hi h4
  have im : (i:ℝ)≤4:=by exact_mod_cast h4
  dsimp only [e,K,θ]
  rw [←Real.rpow_natCast _ (i+3),←Real.rpow_mul vp.le,←Real.rpow_add vp,←Real.rpow_mul vp.le]
  apply Real.rpow_le_rpow_of_exponent_le hm
  push_cast
  nlinarith only [gain,mul_le_mul_of_nonneg_right im hc]

end KS.Stability

