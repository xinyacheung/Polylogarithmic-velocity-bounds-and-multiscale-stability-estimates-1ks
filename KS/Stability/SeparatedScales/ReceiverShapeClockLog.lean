import KS.Stability.SeparatedScales.ReceiverLogCore
import KS.Stability.Reverse.JointNormalizedShapeJetIdentity
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Convert the native true shape-clock jets on the larger normalized
interval to the polynomial fit consumed by the logarithmic physical
core. Its constant and threshold precede the solution and the phase. -/
theorem separated_scale_receiver_shape_clock_log {θ q C P T : ℝ} (tp : 0<θ) (qp : 0<q) (gap : q<3*θ)
    (cp : 0≤C) (pp : 0≤P) (up : 0≤T) :
    ∃ B : ℝ,0≤B ∧ ∀ᶠ M : ℝ in atTop,
    let τ:=M^(-3*θ)
    let L:=τ⁻¹^2
    let H:=Real.log M
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {t k ξ m : ℝ},0<t → 0<k →
    ∀ Φ : ℝ→ℝ,ContDiff ℝ 4 Φ →
    let U:=physicalKSHeightSlope φ hφ t
    let f:=fun y=>(U (ξ+k⁻¹*y)-m)/k^3-Φ y
    (∫ x,|x| * |deriv Φ x|)≤P →
    (∀ y∈Icc (-L) L,|deriv f y|≤3*C*τ ∧ |f y|≤C*τ*(3*(∫ x,|x| * |deriv Φ x|)+2*T+3*|y|)) →
    (∀ y, -L≤y → y+16*τ^4≤L → |iteratedDeriv 2 f y|≤99361*C*τ^13 ∧
      |iteratedDeriv 3 f y|≤6210*C*τ^9 ∧ |iteratedDeriv 4 f y|≤388*C*τ^5) →
    ∀ x∈Icc (ξ-H/k) (ξ+H/k),let y:=k*(x-ξ)
      |(U x-m)/k^3-Φ y|≤B*M^(-q) ∧ ∀ (i:ℕ),1 ≤ i → i ≤ 4 →
        |iteratedDeriv i U x/(k^3*k^i)-iteratedDeriv i Φ y|≤B*M^(-q) := by
  let e:=3*θ-q
  have ep : 0<e:=sub_pos.mpr gap
  let B:=C*(100000+3*P+2*T)
  have bp : 0≤B:=by dsimp only [B];positivity
  have log:=separated_scale_receiver_log_core 1 1 1 e 0 1 (by norm_num) (by norm_num) (by norm_num) ep (by norm_num) (by norm_num)
  refine ⟨B,bp,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),log,(tendsto_rpow_atTop ep).eventually (eventually_ge_atTop (16:ℝ)),
    (tendsto_rpow_atTop (by dsimp only [e];linarith only [tp,qp] : 0<6*θ-e)).eventually (eventually_ge_atTop (2:ℝ))] with M hm logp big twice
  intro τ L H φ hφ t k ξ m ht kp Φ cΦ U f moment low high x xx y
  have vp:=zero_lt_one.trans_le hm
  have τp : 0<τ:=Real.rpow_pos_of_pos vp _
  have τ1 : τ≤1:=Real.rpow_le_one_of_one_le_of_nonpos hm (by linarith only [tp])
  have tx : τ≤M^(-q):=Real.rpow_le_rpow_of_exponent_le hm (by linarith only [gap])
  have H1 : 1≤H:=by simpa only [one_mul] using logp.1
  have H4 : H≤H^4:=by simpa only [pow_one] using pow_le_pow_right₀ H1 (by decide : 1≤4)
  have hB : H≤M^e:=by
    have d:=logp.2.2.1
    simp only [one_mul,Real.rpow_neg vp.le,←div_eq_mul_inv] at d
    exact H4.trans (by simpa only [one_mul] using (div_le_iff₀ (Real.rpow_pos_of_pos vp e)).mp d)
  have htt : τ*H≤M^(-q):=by
    have r:=mul_le_mul_of_nonneg_left hB τp.le
    change M^(-3*θ)*H≤M^(-q)
    convert r using 1
    rw [←Real.rpow_add vp];congr 1;dsimp only [e];ring
  have Lpow : L=M^(6*θ):=by
    dsimp only [L,τ];rw [←Real.rpow_neg vp.le,←Real.rpow_natCast _ 2,←Real.rpow_mul vp.le];congr 1;push_cast;ring
  have wide : H+16≤L:=by
    have r:=mul_le_mul_of_nonneg_right twice (Real.rpow_nonneg vp.le e)
    rw [←Real.rpow_add vp,sub_add_cancel] at r
    rw [Lpow];linarith only [r,hB,big]
  have zlo:=mul_le_mul_of_nonneg_left xx.1 kp.le
  have zhi:=mul_le_mul_of_nonneg_left xx.2 kp.le
  have left : k*(ξ-H/k)=k*ξ-H:=by field_simp
  have right : k*(ξ+H/k)=k*ξ+H:=by field_simp
  rw [left] at zlo;rw [right] at zhi
  have yin : |y|≤H:=by dsimp only [y];exact abs_le.mpr ⟨by linarith only [zlo],by linarith only [zhi]⟩
  have inL : y∈Icc (-L) L:=⟨by linarith only [(abs_le.mp yin).1,wide],by linarith only [(abs_le.mp yin).2,wide]⟩
  have hc : y+16*τ^4≤L:=by linarith only [(abs_le.mp yin).2,wide,show τ^4≤1 from pow_le_one₀ τp.le τ1]
  obtain ⟨slope,val⟩:=low y inL
  obtain ⟨h2,h3,h4⟩:=high y inL.1 hc
  have back : ξ+k⁻¹*y=x:=by dsimp only [y];field_simp;ring
  have v0:=Real.rpow_nonneg vp.le (-q)
  have cap : |f y|≤B*M^(-q):=by
    have v:=mul_le_mul_of_nonneg_left (show 3*(∫ x,|x| * |deriv Φ x|)+2*T+3*|y|≤3*P+2*T+3*H by linarith only [moment,yin]) (mul_nonneg cp τp.le)
    have one:=mul_le_mul_of_nonneg_left tx (mul_nonneg cp (show 0≤3*P+2*T by positivity))
    have two:=mul_le_mul_of_nonneg_left htt cp
    have extra:=mul_nonneg cp v0
    dsimp only [B];nlinarith only [val,v,one,two,extra]
  have ncap (j n : ℕ) (coef : ℝ) (n1 : 1≤n) (cb : 0≤coef) (cv : coef≤100000)
      (z : |iteratedDeriv j f y|≤coef*C*τ^n):|iteratedDeriv j f y|≤B*M^(-q):=by
    have pow : τ^n≤τ:=by simpa only [pow_one] using pow_le_pow_of_le_one τp.le τ1 n1
    have b : coef*C≤B:=by dsimp only [B];nlinarith only [mul_le_mul_of_nonneg_right cv cp,mul_nonneg cp pp,mul_nonneg cp up]
    exact z.trans (mul_le_mul b (pow.trans tx) (pow_nonneg τp.le _) bp)
  constructor
  · simpa only [f,back] using cap
  intro i i1 i4
  have id:=(reverse_joint_normalized_shape_jet_identity (φ:=φ) (hφ:=hφ) (k:=k) (ξ:=ξ) (m:=m) ht kp i i1 Φ (cΦ.of_le (by exact_mod_cast i4))).2 y
  change iteratedDeriv i f y=iteratedDeriv i U (ξ+k⁻¹*y)/(k^3*k^i)-iteratedDeriv i Φ y at id
  rw [back] at id
  rw [←id]
  rcases (by omega : i=1 ∨ i=2 ∨ i=3 ∨ i=4) with rfl|rfl|rfl|rfl
  · exact ncap 1 1 3 (by decide) (by norm_num) (by norm_num) (by simpa only [iteratedDeriv_one,pow_one] using slope)
  · exact ncap 2 13 99361 (by decide) (by norm_num) (by norm_num) h2
  · exact ncap 3 9 6210 (by decide) (by norm_num) (by norm_num) h3
  · exact ncap 4 5 388 (by decide) (by norm_num) (by norm_num) h4

end KS.Stability
