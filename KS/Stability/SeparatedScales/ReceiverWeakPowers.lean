import KS.Stability.SeparatedScales.ReceiverPowers
open Set Filter
namespace KS.Stability

theorem separated_scale_receiver_weak_powers {c δ : ℝ} (weak : c≤1/1000000000)
    (gain : (3/10000000000+2/10000000000:ℝ)<4*c/3)
    (_sample : c/3<δ) (radius : δ≤1/3) (B J : ℝ) :
    ∀ᶠ V : ℝ in atTop,
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let v:=V^(1-1/1000000000:ℝ)
    let K:=V^(1-c)
    let r:=V^(-1/3+δ)
    let d:=(δ-c/3)/(1-c)
    let loss : ℝ:=3/10000000000+2/10000000000
    1≤V ∧ v≤K ∧ J≤K ∧ r=K^(-1/3+d) ∧ 2*r≤h*V*V^(-(1/1000000:ℝ))/16 ∧
      B*K^(4/3:ℝ)≤V^(4/3-loss)/65536 ∧ B*K^(2/3:ℝ)≤V^(2/3-loss/2)/65536 := by
  let e : ℝ:=3/10000000000+2/10000000000
  have cp : 0<1-c:=by linarith only [weak]
  have pay (a b C : ℝ) (ab : a<b) : ∀ᶠ V : ℝ in atTop,C*V^a≤V^b := by
    filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop (sub_pos.mpr ab)).eventually (eventually_ge_atTop C)] with V vp big
    have H:=mul_le_mul_of_nonneg_right big (Real.rpow_nonneg vp.le a)
    rwa [←Real.rpow_add vp,sub_add_cancel] at H
  let g : ℝ:=(-(1/3))*4+3/4+1-1/1000000
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop cp).eventually (eventually_ge_atTop J),
    pay ((1-c)*(4/3)) (4/3-e) (65536*B) (by dsimp only [e];linarith only [gain]),
    pay ((1-c)*(2/3)) (2/3-e/2) (65536*B) (by dsimp only [e];linarith only [gain]),
    (tendsto_rpow_atTop (show 0<g by norm_num [g])).eventually (eventually_ge_atTop (32:ℝ))] with V V1 high four two room
  intro h v K r d loss
  have vp:=zero_lt_one.trans_le V1
  have idr : r=K^(-1/3+d):=by
    dsimp only [r,K,d];rw [←Real.rpow_mul vp.le];congr 1;field_simp;ring
  have span : h*V*V^(-(1/1000000:ℝ))=V^g := by
    let a : ℝ:=(-(1/3))*4+3/4
    have h₀ : h=V^a := by dsimp only [h,a];rw [←Real.rpow_natCast (V^(-(1/3:ℝ))) 4,←Real.rpow_mul vp.le,←Real.rpow_add vp];norm_num
    have h₁ : h*V=V^(a+1) := by rw [Real.rpow_add vp,Real.rpow_one,h₀]
    rw [h₁,←Real.rpow_add vp];congr 1
  have r1 : r≤1:=Real.rpow_le_one_of_one_le_of_nonpos V1 (by linarith only [radius])
  refine ⟨V1,Real.rpow_le_rpow_of_exponent_le V1 (by linarith only [weak]),high,idr,?_,?_,?_⟩
  · rw [span];apply (mul_le_mul_of_nonneg_left r1 (show 0≤(2:ℝ) by norm_num)).trans
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    convert room using 1; norm_num
  · change B*(V^(1-c))^(4/3:ℝ)≤V^(4/3-e)/65536
    rw [←Real.rpow_mul vp.le];linarith only [four]
  · change B*(V^(1-c))^(2/3:ℝ)≤V^(2/3-e/2)/65536
    rw [←Real.rpow_mul vp.le];linarith only [two]

end KS.Stability
