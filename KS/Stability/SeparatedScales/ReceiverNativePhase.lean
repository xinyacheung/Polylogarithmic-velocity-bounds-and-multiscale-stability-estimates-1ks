import KS.Stability.SeparatedScales.ReceiverShapeClockRaw
import KS.Stability.SeparatedScales.ReceiverClockRoom
import KS.Stability.SeparatedScales.ReceiverFrozenClockData

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Raw core jets from the native minimizing-phase equation and the same
physical curvature debit used on the two wings. All reference bounds and
all Galilean regularity data are supplied by the actual protected receiver. -/
theorem separated_scale_receiver_native_phase
    {θ q σ : ℝ} (th : 0<θ) (qp : 0<q) (qt : q<3*θ)
    (loss : (1/1000000:ℝ)≤3*θ) (extent : 6*θ≤5/1000000) (good : 3*θ≤σ) :
    ∃ Bfit : ℝ,0≤Bfit ∧ ∀ᶠ M : ℝ in atTop,let L:=M^(5/1000000:ℝ)
    ∀ {Φ Ct} (_F : RitzModeLedger.FrozenReference Φ Ct)
    {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {D α : ℝ} (p : HLProtectedReceiver φ hφ M D α),0≤D →
    ∀ {t X ξ m k pre post : ℝ}, t∈Icc p.start p.finish → |X-p.center t|≤3*p.width →
    |ξ-X|≤M^D*M → |m-p.layer.speed|≤M → 0<k → M^(1-(1/1000000:ℝ))/16≤k^3 → k^3≤M →
    ∀ χ ψ : ℝ→ℝ,Continuous χ → HasCompactSupport χ → (∀ x,χ x∈Icc (0:ℝ) 1) →
    (∀ x,χ x≠0 → |x-X|≤4*(M^D)*M) → ContDiff ℝ 2 ψ →
    let U:=physicalKSHeightSlope φ hφ t
    let V:=fun x=>U x-m-k^3*Φ (k*(x-ξ))
    let obj:=fun Y=>∫ x,χ x*(U x-m-k^3*Φ (k*(x-Y)))^2
    (∀ Y,obj ξ≤obj Y) → (∀ z,|z|≤L → χ (ξ+k⁻¹*z)=1) →
    pre≤ξ-L/k → ξ+L/k≤post → (∀ x∈Ioo (ξ-L/k) (ξ+L/k),ψ x=1) →
    (∫ x in pre..post,(deriv (deriv (ψ*V)) x)^2)≤(k^3)^3*M^(-30*σ) →
    ∀ x∈Icc (ξ-Real.log M/k) (ξ+Real.log M/k),let y:=k*(x-ξ)
      |(U x-m)/k^3-Φ y|≤Bfit*M^(-q) ∧ ∀ (i:ℕ),1 ≤ i → i ≤ 4 →
        |iteratedDeriv i U x/(k^3*k^i)-iteratedDeriv i Φ y|≤Bfit*M^(-q) := by
  obtain ⟨B,hB,native⟩:=separated_scale_receiver_shape_clock_raw
  obtain ⟨P,p0,ref⟩:=separated_scale_receiver_frozen_clock_data
  let C:=B*16^3+30124+32
  have C1 : 1≤C:=by dsimp only [C];linarith
  obtain ⟨Bfit,b0,fit⟩:=native th qp qt C1 p0 p0
  refine ⟨Bfit,b0,?_⟩
  have power:=separated_scale_receiver_long_wing_powers (g:=1/1000000) (d:=2/1000000) (b:=5/1000000) qp (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [fit,power,(tendsto_rpow_atTop (by linarith only [th] : 0<6*θ)).eventually (eventually_ge_atTop P)] with M N H large
  intro L Φ Ct F φ hφ D α p d0 t X ξ m k pre post ht hx near mid kp macroAmp bound χ ψ cχ compact range support cψ U V obj best plat pl pu flat cost
  obtain ⟨hm,_,pw⟩:=H
  obtain ⟨size,_,_,ratio⟩:=pw k kp macroAmp bound
  have vp:=zero_lt_one.trans_le hm
  let r:=M^(-(1/3:ℝ))
  let τ:=M^(-3*θ)
  let H₀:=τ⁻¹^2
  obtain ⟨prec,extent'⟩:=separated_scale_receiver_clock_precision hm macroAmp loss extent
  have τp : 0<τ:=Real.rpow_pos_of_pos vp _
  have hp : 0<H₀:=pow_pos (inv_pos.mpr τp) _
  have heq : H₀=M^(6*θ):=by
    dsimp only [H₀,τ];rw [←Real.rpow_neg vp.le,←Real.rpow_natCast _ 2,←Real.rpow_mul vp.le];congr 1;push_cast;ring
  have big : P≤H₀:=by rwa [heq]
  have lp : 0<L:=Real.rpow_pos_of_pos vp _
  obtain ⟨age,cap,inside,mag⟩:=separated_scale_receiver_clock_room (L:=H₀) p ht hx hm d0 near mid kp hp.le
    ((div_le_div_of_nonneg_right extent' kp.le).trans size) ratio loss th.le (by norm_num : (0:ℝ)≤30124) χ support
  obtain ⟨di,mi,mom,left,right,tail⟩:=ref F
  have tail' : (∫ x in {x:ℝ|H₀< |x|},|deriv Φ x|)≤min 1 (P*τ^2):=by
    refine le_min ((tail H₀ hp).trans ((div_le_one hp).mpr big)) ?_
    simpa only [H₀,inv_pow,div_inv_eq_mul] using tail H₀ hp
  have rp : 0<r:=Real.rpow_pos_of_pos vp _
  have r1 : r^2≤1:=pow_le_one₀ rp.le (Real.rpow_le_one_of_one_le_of_nonpos hm (by norm_num))
  have lcomp : H₀/k≤L/k:=div_le_div_of_nonneg_right extent' kp.le
  have lpos:=div_nonneg hp.le kp.le
  have frompre : pre≤ξ-H₀/k:=by linarith only [pl,lcomp]
  have topost : ξ+H₀/k≤post:=by linarith only [pu,lcomp]
  have tp : 0<t:=by linarith only [age,pow_nonneg rp.le 4]
  have Uc : ContDiff ℝ 2 U:=(physicalKSHeightSlope_space_contDiff_four φ hφ tp).of_le (by norm_num)
  have Vc : ContDiff ℝ 2 V:=(Uc.sub contDiff_const).sub (contDiff_const.mul ((F.regular.of_le (by norm_num : (2:WithTop ℕ∞)≤6)).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have cont:Continuous (deriv (deriv (ψ*V))):=(show ContDiff ℝ 0 _ from (cψ.mul Vc).deriv'.deriv').continuous
  have loc:=intervalIntegral.integral_mono_interval (μ:=volume) frompre (by linarith only [lpos] : ξ-H₀/k≤ξ+H₀/k) topost (.of_forall fun _=>sq_nonneg _) ((cont.pow 2).intervalIntegrable pre post)
  apply N (p:=p.layer.speed) (s:=p.layer.epoch) (a:=t) (b:=t) (u:=p.layer.u) (v:=p.layer.v) (r:=r) (k:=k) (ξ:=ξ) (m:=m) (κ:=σ) (J:=16) (Z:=30124) hm good rp r1 age cap ⟨le_rfl,le_rfl⟩ kp prec (by norm_num) (by norm_num) (by dsimp only [C];linarith) Φ χ ψ F.regular cχ compact range
  · intro x
    have cap': |deriv Φ x|≤100:=by
      have j:=F.jets x 1 (by decide) (by decide)
      rw [iteratedDeriv_one] at j
      exact j.trans (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))))
    exact ⟨(F.amplitude x).trans (by norm_num),cap'.trans (by norm_num),F.sixth_cap x⟩
  · exact di
  · exact mi
  · exact mom
  · exact left
  · exact right
  · exact best
  · exact fun y hy=>plat y (hy.trans extent')
  · intro x hx'
    change x∈Ioo (ξ-H₀/k) (ξ+H₀/k) at hx'
    apply flat x
    exact ⟨by linarith only [hx'.1,lcomp],by linarith only [hx'.2,lcomp]⟩
  · intro y hy
    exact (mag y hy).trans (div_le_div_of_nonneg_right (by dsimp only [C];linarith only [hB]) τp.le)
  · exact tail'
  · exact inside
  · exact loc.trans cost

end KS.Stability


