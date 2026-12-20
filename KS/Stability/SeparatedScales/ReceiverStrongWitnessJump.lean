import KS.Stability.SeparatedScales.ReceiverShoulderJets
import KS.Stability.SeparatedScales.ReceiverMiddle
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- An actually excited cutoff rules out every intermediate calibrated
front. The argument works even when a tiny candidate k would place the
ends of its formal log-core outside the parent: all small-scale estimates
are applied only at the actual witness. -/
theorem separated_scale_receiver_strong_witness_jump
    {c d s B : ℝ} (hc : 0≤c) (c1 : c≤1) (sp : 0<s) (ss : s≤1/3) (gain : 7*c/3≤s)
    (bp : 1≤B) (wg : (3/10000000000+2/10000000000:ℝ)<4*c/3)
    (space : 4*c/3<d) (time : c+(3/10000000000+2/10000000000:ℝ)<d) (d1 : d≤1/3) :
    ∀ᶠ M : ℝ in atTop,∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {D α : ℝ}
    (p : HLProtectedReceiver φ hφ M D α),0≤D → ∀ {t x ξ k m γ H l u : ℝ},
    t∈Icc p.start p.finish → |x-p.center t|≤3*p.width → ¬receiverWeakFlankPoint φ hφ c d M t x →
    |ξ-x|≤M^D*M → 0<k → k^3≤M → 0<γ → (s/γ)*Real.log M≤H →
    ∀ Φ ψ : ℝ→ℝ,ContDiff ℝ 6 Φ → ContDiff ℝ 2 ψ →
    (∀ y,|Φ y|≤B ∧ |iteratedDeriv 6 Φ y|≤B) →
    (∀ y,∀ (i:ℕ),1 ≤ i → i ≤ 4 → |iteratedDeriv i Φ y|≤B*Real.exp (-γ*|y|)) →
    let U:=physicalKSHeightSlope φ hφ t
    let ℓ:=M^(-1/3+s)
    let z:=k*(x-ξ)
    |(U ξ-m)/k^3-Φ 0|≤1 →
    (|z|≤H → ∀ (i:ℕ),1 ≤ i → i ≤ 4 → |iteratedDeriv i U x/(k^3*k^i)-iteratedDeriv i Φ z|≤1) →
    (H < |z| → l≤x ∧ x+ℓ≤u ∧ (∀ y∈Ioo x (x+ℓ),ψ y=1) ∧
      (∫ y in l..u,(deriv (deriv (ψ*(U-(fun z=>m+k^3*Φ (k*(z-ξ)))))) y)^2)≤(k^3)^3*M^(-30*s)) →
    3*M^(1-c)<k^3 := by
  obtain ⟨C,c0,S⟩:=separated_scale_receiver_shoulder_jets hc sp gain B bp
  let A:=max C (27*(B+1))
  have A0:=c0.trans (le_max_left C (27*(B+1)))
  filter_upwards [eventually_ge_atTop (1:ℝ),S,separated_scale_receiver_middle A A0 hc c1 wg space time d1] with M hm far middle
  intro φ hφ D α p d0 t x ξ k m γ H l u ht hx hot nearby kp ku γp range Φ ψ cΦ cψ bounds tails U ℓ z center fit outer
  have B0:=zero_le_one.trans bp
  have vp:=zero_lt_one.trans_le hm
  let K:=M^(1-c)
  have Kp : 0<K:=Real.rpow_pos_of_pos vp _
  have K1 : 1≤K:=Real.one_le_rpow hm (sub_nonneg.mpr c1)
  have buffer : 1≤M^D*M:=one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hm d0) hm
  have pw : 0≤p.width:=by linarith only [hx,abs_nonneg (x-p.center t)]
  have past (y : ℝ) (dist : |y-x|≤M^D*M):=p.foot t ht y (by linarith only [abs_sub_le y x (p.center t),dist,hx,pw,buffer])
  have tp : 0<t:=(past ξ nearby).2.1.trans_le (sub_le_self _ (by positivity))
  by_contra! low
  apply hot
  apply middle p d0 ht hx
  intro i i1 i4
  have expo : 0≤1+(i:ℝ)/3:=by positivity
  have qpos:=Real.rpow_nonneg Kp.le (1+(i:ℝ)/3)
  by_cases inside : |z|≤H
  · have fitted:=fit inside i i1 i4
    have decay : Real.exp (-γ*|z|)≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr γp.le) (abs_nonneg _))
    have cap:=(tails z i i1 i4).trans (mul_le_of_le_one_right B0 decay)
    have tr:=abs_sub_le (iteratedDeriv i U x/(k^3*k^i)) (iteratedDeriv i Φ z) 0
    simp only [sub_zero] at tr
    have norm : |iteratedDeriv i U x/(k^3*k^i)|≤B+1:=by linarith only [tr,fitted,cap]
    have den:=mul_pos (pow_pos kp 3) (pow_pos kp i)
    rw [abs_div,abs_of_pos den,div_le_iff₀ den] at norm
    let b:=1+(i:ℝ)/3
    have dim : k^3*k^i=(k^3)^b:=by
      dsimp only [b];rw [Real.rpow_add (pow_pos kp 3),Real.rpow_one,←Real.rpow_natCast k 3,←Real.rpow_mul kp.le]
      congr 1;norm_num only [Nat.cast_ofNat];rw [show (3:ℝ)*((i:ℝ)/3)=(i:ℝ) by ring,Real.rpow_natCast]
    have im : (i:ℝ)≤4:=by exact_mod_cast i4
    have ratio : (3:ℝ)^b≤27:=by
      apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) (show b≤3 by dsimp only [b];linarith only [im])).trans_eq
      norm_num
    have up:=Real.rpow_le_rpow (pow_nonneg kp.le 3) low expo
    rw [Real.mul_rpow (by norm_num) Kp.le] at up
    have scale:=mul_le_mul_of_nonneg_left (up.trans (mul_le_mul_of_nonneg_right ratio qpos)) (show 0≤B+1 by positivity)
    rw [dim] at norm
    exact (norm.trans (scale.trans_eq (by ring : (B+1)*(27*K^b)=27*(B+1)*K^b))).trans (mul_le_mul_of_nonneg_right (le_max_right ..) qpos)
  · obtain ⟨lx,xu,flat,cost⟩:=outer (lt_of_not_ge inside)
    have ℓ1 : ℓ≤1:=Real.rpow_le_one_of_one_le_of_nonpos hm (by linarith only [ss])
    have supply:=far tp kp ku γp Φ ψ cΦ cψ bounds tails (past ξ nearby) center (fun y hy=>past y (by
      rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
      change y∈Icc x (x+ℓ) at hy
      linarith only [hy.2,ℓ1,buffer])) lx xu flat cost (range.trans (le_of_not_ge inside))
    exact (supply i i1 i4).trans (mul_le_mul_of_nonneg_right (le_max_left ..) qpos)

end KS.Stability
