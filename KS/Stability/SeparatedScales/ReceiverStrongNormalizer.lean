import KS.Stability.SeparatedScales.ReceiverMiddle
import KS.Stability.DeepWings.ActualMicroSaturation
open Set Filter MeasureTheory SchwartzMap
open scoped Topology
namespace KS.Stability

/-- At intermediate amplitudes the same raw fit pays the true weak
coefficients. Above 3K the real microscopic half jump is the denominator
throughout the registration wherever the same two measured fits hold. -/
theorem separated_scale_receiver_strong_normalizer (B : ℝ) (bp : 0≤B) {c δR : ℝ} (hc : 0≤c) (c1 : c≤1)
    (gain : (3/10000000000+2/10000000000:ℝ)<4*c/3)
    (space : 4*c/3<δR) (time : c+(3/10000000000+2/10000000000:ℝ)<δR) (hs : δR≤1/3) :
    ∀ᶠ V : ℝ in atTop,∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {D α : ℝ}
    (p : HLProtectedReceiver φ hφ V D α),0≤D → ∀ {t x : ℝ},
    t∈Icc p.start p.finish → |x-p.center t|≤3*p.width →
    let K:=V^(1-c)
    let R:=V^(-1/3+δR)
    ∀ (rp : 0<R) (k E mₛ : ℝ),0<k → E≤k^3/4 →
    let m:=physicalTwoFlankCenter φ hφ R rp t
    let a:=physicalTwoFlankHalfJump φ hφ R rp t
    let A:=physicalTwoFlankAmplitude φ hφ R rp K t
    |m x-mₛ|≤E → |a x-k^3|≤E →
    (∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i (physicalKSHeightSlope φ hφ t) x/(k^3*k^i)|≤B) →
    (k^3≤3*K → receiverWeakFlankPoint φ hφ c δR V t x) ∧
    (3*K<k^3 → 2*K<a x ∧ K≤k^3 ∧ |(m x-mₛ)/k^3|≤E/k^3 ∧ |A x/k^3-1|≤E/k^3 ∧ A=ᶠ[𝓝 x] a) := by
  filter_upwards [separated_scale_receiver_middle (27*B) (by positivity) hc c1 gain space time hs,eventually_ge_atTop (1:ℝ)] with V pay V1
  intro φ hφ D α p d0 t x ht hx K R rp k E mₛ kp small m a A center amp jets
  have Kp : 0<K:=Real.rpow_pos_of_pos (zero_lt_one.trans_le V1) _
  have ap:=pow_pos kp 3
  constructor
  · intro low
    apply pay p d0 ht hx
    intro i i1 i4
    let e:=1+(i:ℝ)/3
    have ep : 0≤e:=by dsimp only [e];positivity
    have dpos:=mul_pos ap (pow_pos kp i)
    have H:=jets i i1 i4
    rw [abs_div,abs_of_pos dpos,div_le_iff₀ dpos] at H
    have kd : k^3*k^i=(k^3)^e:=by
      dsimp only [e];rw [Real.rpow_add ap,Real.rpow_one,←Real.rpow_natCast k 3,←Real.rpow_mul kp.le]
      congr 1;norm_num only [Nat.cast_ofNat];rw [show (3:ℝ)*((i:ℝ)/3)=(i:ℝ) by ring,Real.rpow_natCast]
    have ip : (i:ℝ)≤4:=by exact_mod_cast i4
    have ce : (3:ℝ)^e≤27:=by
      apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) (show e≤3 by dsimp only [e];linarith only [ip])).trans_eq
      norm_num
    have up:=Real.rpow_le_rpow ap.le low ep
    rw [Real.mul_rpow (by norm_num) Kp.le] at up
    rw [kd] at H
    apply H.trans
    have cmp:=mul_le_mul_of_nonneg_left (up.trans (mul_le_mul_of_nonneg_right ce (Real.rpow_nonneg Kp.le _))) bp
    convert cmp using 1; ring
  · intro large
    have info:=(finite_HL_receiver_point_data p V1 ht hx).2.2.1
    have tp : 0<t:=info.2.1.trans_le (sub_le_self _ (by positivity))
    have alt:=actual_deep_wing_micro_saturation_split φ hφ tp rp Kp ap small amp
    rcases alt with low|⟨high,floor,eq,_⟩
    · exact (large.not_ge low.2).elim
    refine ⟨high,floor,?_,?_,eq⟩
    · rw [abs_div,abs_of_pos ap];exact div_le_div_of_nonneg_right center ap.le
    · have atx:=eq.self_of_nhds
      change A x=a x at atx
      rw [atx,show a x/k^3-1=(a x-k^3)/k^3 by field_simp,abs_div,abs_of_pos ap]
      exact div_le_div_of_nonneg_right amp ap.le

end KS.Stability
