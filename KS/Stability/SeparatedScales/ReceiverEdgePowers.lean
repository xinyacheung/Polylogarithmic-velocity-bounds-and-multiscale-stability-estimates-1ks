import KS.Stability.SeparatedScales.ReceiverPowers
open Set Filter
namespace KS.Stability

/-- All signed edge margins are chosen on the canonical physical scales
before the receiver, its labels or its observed high-pressure set. -/
theorem separated_scale_receiver_edge_powers (B : ℝ) (Bp : 0<B) :
    ∀ᶠ V : ℝ in atTop,∀ h : ℝ,0<h →
    let T:=h*V^(1/6000:ℝ)
    let W:=7*(h*V*V^(1/12000:ℝ))
    let P:=B*V^(2-1/1000:ℝ)
    let A:=V^(1-1/1000000:ℝ)/8
    let ρ:=6*Real.sqrt (P*(2*T)/h)
    0<T ∧ 0<W ∧ 0<A ∧ 0<ρ ∧
      W/T+ρ+P/A≤A/2 ∧ ρ*T≤h*V^(1+1/12000:ℝ) := by
  have dominate (x y C : ℝ) (lt : x<y) : ∀ᶠ V : ℝ in atTop,C*V^x≤V^y := by
    filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop (sub_pos.mpr lt)).eventually (eventually_ge_atTop C)] with V vp big
    have H:=mul_le_mul_of_nonneg_right big (Real.rpow_nonneg vp.le x)
    rwa [←Real.rpow_add vp,sub_add_cancel] at H
  let v : ℝ:=1-1/1000000
  let w : ℝ:=1-1/12000
  let e : ℝ:=1-1/2400
  let g : ℝ:=2-1/1000-v
  filter_upwards [eventually_gt_atTop (0:ℝ),dominate w v (48*7) (by norm_num [w,v]),
    dominate e v (48*(6*Real.sqrt (2*B))) (by norm_num [e,v]),
    dominate g v (48*(8*B)) (by norm_num [g,v]),
    dominate (e+1/6000) (1+1/12000) (6*Real.sqrt (2*B)) (by norm_num [e])] with V vp bw br bg bo
  intro h hp T W P A ρ
  have tp : 0<T:=mul_pos hp (Real.rpow_pos_of_pos vp _)
  have wp : 0<W:=by dsimp only [W];positivity
  have ap : 0<A:=div_pos (Real.rpow_pos_of_pos vp _) (by norm_num)
  have pp : 0<P:=mul_pos Bp (Real.rpow_pos_of_pos vp _)
  have rp : 0<ρ:=by dsimp only [ρ];positivity
  have wh : W/T=7*V^w := by
    apply (div_eq_iff tp.ne').mpr
    change 7*(h*V*V^(1/12000:ℝ))=7*V^w*(h*V^(1/6000:ℝ))
    have lhs : V*V^(1/12000:ℝ)=V^(1+1/12000:ℝ) := by rw [Real.rpow_add vp,Real.rpow_one]
    have rhs : V^w*V^(1/6000:ℝ)=V^(1+1/12000:ℝ) := by rw [←Real.rpow_add vp];norm_num [w]
    linear_combination 7*h*lhs-7*h*rhs
  have inner : P*(2*T)/h=2*B*(V^e)^2 := by
    apply (div_eq_iff hp.ne').mpr
    have eq : V^(2-1/1000:ℝ)*V^(1/6000:ℝ)=(V^e)^2 := by
      rw [←Real.rpow_add vp,←Real.rpow_natCast _ 2,←Real.rpow_mul vp.le];norm_num [e]
    dsimp only [P,T];linear_combination 2*B*h*eq
  have rr : ρ=6*Real.sqrt (2*B)*V^e := by dsimp only [ρ];rw [inner,Real.sqrt_mul (by positivity),Real.sqrt_sq (Real.rpow_nonneg vp.le _)];ring
  have gg : P/A=8*B*V^g := by
    apply (div_eq_iff ap.ne').mpr
    have eq : V^g*V^v=V^(2-1/1000:ℝ) := by rw [←Real.rpow_add vp];dsimp only [g];rw [sub_add_cancel]
    change B*V^(2-1/1000:ℝ)=8*B*V^g*(V^v/8);linear_combination -B*eq
  refine ⟨tp,wp,ap,rp,?_,?_⟩
  · rw [wh,rr,gg];change _≤(V^v/8)/2
    have total:=add_le_add (add_le_add bw br) bg
    have q : 48*(7*V^w+6*Real.sqrt (2*B)*V^e+8*B*V^g)≤3*V^v := by convert total using 1 <;> ring
    have normed:=div_le_div_of_nonneg_right q (by norm_num : (0:ℝ)≤48)
    convert normed using 1 <;> ring
  · rw [rr];change 6*Real.sqrt (2*B)*V^e*(h*V^(1/6000:ℝ))≤h*V^(1+1/12000:ℝ)
    rw [Real.rpow_add vp e (1/6000:ℝ)] at bo
    nlinarith only [mul_le_mul_of_nonneg_left bo hp.le]

end KS.Stability
