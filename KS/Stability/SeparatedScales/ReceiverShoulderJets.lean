import KS.Stability.SeparatedScales.ReceiverShoulderPowers
import KS.Stability.Flanks.PhysicalShoulder
import KS.Stability.DeepWings.ActualShapeClockShoulderPressure
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

private theorem actual_wave_jet {k ξ m : ℝ} (Φ : ℝ→ℝ) (i : ℕ) (ip : 0 < i) (cf : ContDiff ℝ i Φ) (x : ℝ) :
    iteratedDeriv i (fun z=>m+k^3*Φ (k*(z-ξ))) x=k^(i+3)*iteratedDeriv i Φ (k*(x-ξ)):=by
  let G:=fun y=>Φ (k*y)
  have gc : ContDiff ℝ i G:=cf.comp (contDiff_const.mul contDiff_id)
  have hc : ContDiff ℝ i (fun y=>G (y-ξ)):=gc.comp (contDiff_id.sub contDiff_const)
  change iteratedDeriv i ((fun _=>m)+(fun y=>k^3*G (y-ξ))) x=_
  rw [iteratedDeriv_add contDiff_const.contDiffAt (contDiff_const.mul hc).contDiffAt,iteratedDeriv_const]
  simp only [ite_eq_right ip.ne',zero_add]
  rw [iteratedDeriv_const_mul _ hc.contDiffAt,iteratedDeriv_comp_sub_const]
  change k^3*iteratedDeriv i G (x-ξ)=_
  rw [show iteratedDeriv i G (x-ξ)=k^i*iteratedDeriv i Φ (k*(x-ξ)) from congrFun (iteratedDeriv_comp_const_mul cf k) (x-ξ)]
  ring

/-- All four true spatial velocity jets on a physical shoulder using
one measured cutoff curvature, root-frequency protection and one raw
core value. No outer value fit to the reference plateaus is required. -/
theorem separated_scale_receiver_shoulder_jets {c s : ℝ} (hc : 0≤c) (sp : 0<s) (gain : 7*c/3≤s)
    (B : ℝ) (bp : 1≤B) :
    ∃ Cfit : ℝ,0≤Cfit ∧ ∀ᶠ M : ℝ in atTop,
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {t p l u k ξ m x γ : ℝ},
    0<t → 0<k → k^3≤M → 0<γ →
    ∀ Φ ψ : ℝ→ℝ,ContDiff ℝ 6 Φ → ContDiff ℝ 2 ψ →
    (∀ y,|Φ y|≤B ∧ |iteratedDeriv 6 Φ y|≤B) →
    (∀ y,∀ (i:ℕ),1 ≤ i → i ≤ 4 → |iteratedDeriv i Φ y|≤B*Real.exp (-γ*|y|)) →
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun y=>m+k^3*Φ (k*(y-ξ))
    let ℓ:=M^(-1/3+s)
    let K:=M^(1-c)
    ProtectedActualFootPast φ hφ p t ξ M → |(U ξ-m)/k^3-Φ 0|≤1 →
    (∀ y∈Icc x (x+ℓ),ProtectedActualFootPast φ hφ p t y M) →
    l≤x → x+ℓ≤u → (∀ y∈Ioo x (x+ℓ),ψ y=1) →
    (∫ y in l..u,(deriv (deriv (ψ*(U-S))) y)^2)≤(k^3)^3*M^(-30*s) →
    (s/γ)*Real.log M≤|k*(x-ξ)| →
    ∀ (i:ℕ),1 ≤ i → i ≤ 4 → |iteratedDeriv i U x|≤Cfit*K^(1+(i:ℝ)/3) := by
  obtain ⟨P,pp,jets⟩:=macro_flank_physical_shoulder
  let Cfit:=100000*(P+B+1)
  have pp0:=zero_le_one.trans pp
  have B0:=zero_le_one.trans bp
  have cp : 0≤Cfit:=by dsimp only [Cfit];positivity
  refine ⟨Cfit,cp,?_⟩
  filter_upwards [separated_scale_receiver_shoulder_powers hc sp gain] with M powers
  intro φ hφ t p l u k ξ m x γ ht kp kM γp Φ ψ cΦ cψ bounds tail U S ℓ K center point past lx xu flat cost wing
  let e:=M^(1/3:ℝ)
  let θ:=M^(-s)
  obtain ⟨hm,ep,cube,tp,t1,room,p30,first,pow⟩:=powers
  have vp:=zero_lt_one.trans_le hm
  have ap:=pow_pos kp 3
  have ke : k≤e:=le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) ep.le (cube.symm ▸ kM)
  have cap (y : ℝ) (h : ProtectedActualFootPast φ hφ p t y M) : |U y-p|≤M:=by
    have H:=h.2.2 0 (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
    simpa only [mul_zero,add_zero] using H
  have nearM : |m-p|≤(B+2)*M:=by
    have raw := (abs_sub_le ((U ξ-m)/k^3) (Φ 0) 0)
    simp only [sub_zero] at raw
    have d : |(U ξ-m)/k^3|≤B+1:=by linarith only [raw,point,(bounds 0).1]
    rw [abs_div,abs_of_pos ap] at d
    have side:=(div_le_iff₀ ap).mp d
    have tr:=abs_sub_le m (U ξ) p
    rw [abs_sub_comm m (U ξ)] at tr
    nlinarith only [tr,cap ξ center,side,mul_le_mul_of_nonneg_left kM (show 0≤B+1 by positivity)]
  have pcap (y : ℝ) (hy : y∈Icc x (x+ℓ)) : |(U-S) y|≤(2*B+3)*M:=by
    have raw:=abs_sub_le (U y) m (S y)
    have wave : |m-S y|≤M*B:=by
      change |m-(m+k^3*Φ (k*(y-ξ)))|≤_
      rw [show m-(m+k^3*Φ (k*(y-ξ)))= -(k^3*Φ (k*(y-ξ))) by ring,abs_neg,abs_mul,abs_of_pos ap]
      exact mul_le_mul kM (bounds _).1 (abs_nonneg _) vp.le
    have tr:=abs_sub_le (U y) p m
    rw [abs_sub_comm p m] at tr
    change |U y-S y|≤_
    linarith only [raw,tr,wave,nearM,cap y (past y hy)]
  have ct : ∀ y,|deriv Φ y|≤B*Real.exp (-γ*|y|):=by intro y;simpa only [iteratedDeriv_one] using tail y 1 (by decide) (by decide)
  have sh:=actual_deep_wing_shape_clock_shoulder_pressure ht hm sp.le ap kM kp rfl (by positivity : 0≤2*B+3) B0 γp Φ ψ (cΦ.of_le (by norm_num)) cψ ct pcap flat lx xu cost wing
  have cS : ContDiff ℝ 6 S:=contDiff_const.add (contDiff_const.mul (cΦ.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have inner (y : ℝ) (hy : y∈Icc x (x+16*(θ^4/e))) : y∈Icc x (x+ℓ):=⟨hy.1,hy.2.trans (add_le_add (le_refl x) room)⟩
  have six (y : ℝ) : |iteratedDeriv 6 S y|≤B*e^9:=by
    rw [actual_wave_jet Φ 6 (by decide) cΦ y,abs_mul,abs_of_pos (pow_pos kp _)]
    calc _ ≤ e^9*B := mul_le_mul (pow_le_pow_left₀ kp.le ke _) (bounds _).2 (abs_nonneg _) (pow_nonneg ep.le _)
         _ = _ := mul_comm _ _
  have orig : (k^3)^3≤e^9:=by calc
      _ ≤ (e^3)^3 := pow_le_pow_left₀ ap.le (cube.symm ▸ kM) _
      _ = _ := by ring
  have curv : (∫ y in l..u,(deriv (deriv (ψ*(U-S))) y)^2)≤B^2*e^9*θ^30:=by
    rw [p30] at cost
    exact cost.trans (mul_le_mul_of_nonneg_right (orig.trans (le_mul_of_one_le_left (pow_nonneg ep.le 9) (one_le_pow₀ bp))) (pow_nonneg tp.le _))
  have hi:=jets ht ep tp t1 bp S ψ cS cψ lx ((add_le_add (le_refl x) room).trans xu)
    (fun y hy=>flat y ⟨hy.1,hy.2.trans_le (add_le_add (le_refl x) room)⟩) (fun y hy=>cube.symm ▸ past y (inner y hy)) (fun y _=>six y) curv
  have decay : Real.exp (-γ*|k*(x-ξ)|)≤θ:=by
    dsimp only [θ];rw [Real.rpow_def_of_pos vp];apply Real.exp_le_exp.mpr
    have fee:=mul_le_mul_of_nonneg_left wing γp.le
    rw [←mul_assoc,show γ*(s/γ)=s by field_simp] at fee
    linarith only [fee]
  have theta (n : ℕ) (n1 : 1≤n) : θ^n≤θ:=by simpa only [pow_one] using pow_le_pow_of_le_one tp.le t1 n1
  have frac (i : ℕ) (i1 : 1 ≤ i) (i4 : i ≤ 4) : |iteratedDeriv i S x|≤B*(e^(i+3)*θ):=by
    rw [actual_wave_jet Φ i i1 (cΦ.of_le (by exact_mod_cast i4.trans (by decide : 4≤6))) x,abs_mul,abs_of_pos (pow_pos kp _)]
    have r:=(tail _ i i1 i4).trans (mul_le_mul_of_nonneg_left decay B0)
    calc _ ≤ e^(i+3)*(B*θ) := mul_le_mul (pow_le_pow_left₀ kp.le ke _) r (abs_nonneg _) (pow_nonneg ep.le _)
         _ = _ := by ring
  have amount (i : ℕ) (n : ℕ) (C : ℝ) (i1 : 1 ≤ i) (i4 : i ≤ 4) (n1 : 1≤n)
      (C0 : 0≤C) (Ce : C≤99361)
      (rel : |iteratedDeriv i U x-iteratedDeriv i S x|≤C*(P+B)*e^(i+3)*θ^n) :
      |iteratedDeriv i U x|≤Cfit*K^(1+(i:ℝ)/3):=by
    have tr:=abs_sub_le (iteratedDeriv i U x) (iteratedDeriv i S x) 0
    simp only [sub_zero] at tr
    have tpay:=mul_le_mul_of_nonneg_left (theta n n1) (show 0≤C*(P+B)*e^(i+3) by positivity)
    have Ccap : C*(P+B)+B≤Cfit:=by dsimp only [Cfit];nlinarith only [mul_le_mul_of_nonneg_right Ce (add_nonneg pp0 B0),pp,B0]
    have m:=mul_le_mul_of_nonneg_right Ccap (mul_nonneg (pow_nonneg ep.le (i+3)) tp.le)
    exact (by nlinarith only [tr,rel,frac i i1 i4,tpay,m] : |iteratedDeriv i U x|≤Cfit*(e^(i+3)*θ)).trans
      (mul_le_mul_of_nonneg_left (pow i i1 i4) cp)
  intro i i1 i4
  rcases (by omega : i=1 ∨ i=2 ∨ i=3 ∨ i=4) with rfl|rfl|rfl|rfl
  · rw [iteratedDeriv_one]
    have pay:=mul_le_mul_of_nonneg_left first (show 0≤3*(2*B+3)+2+B by positivity)
    have price : 3*(2*B+3)+2+B≤Cfit:=by dsimp only [Cfit];linarith only [pp,bp]
    norm_num only [Nat.cast_one,show (1+1/3:ℝ)=4/3 by norm_num]
    exact (sh.trans pay).trans (mul_le_mul_of_nonneg_right price (Real.rpow_nonneg (Real.rpow_nonneg vp.le _) _))
  · exact amount 2 13 99361 (by decide) (by decide) (by decide) (by norm_num) le_rfl hi.1
  · exact amount 3 9 6210 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hi.2.1
  · exact amount 4 5 388 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hi.2.2

end KS.Stability
