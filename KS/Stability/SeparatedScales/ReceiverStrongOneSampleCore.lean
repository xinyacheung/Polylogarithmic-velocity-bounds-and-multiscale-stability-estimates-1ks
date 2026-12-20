import KS.Stability.SeparatedScales.ReceiverStrongOneSample
import KS.Stability.Reverse.JointMatchedScale
import KS.Stability.SeparatedScales.ReceiverLogCore
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- All two-wing calibration inputs on a logarithmic core come from one
actual pair measured at the phase. The normalized variation pays a
strictly positive power for every exponent below d-4c/3. -/
theorem separated_scale_receiver_strong_one_sample_core {c d s ℓ : ℝ}
    (hc : 0≤c) (sp : 0<s) (room : s+4*c/3<d) (lp : 0<ℓ) :
    ∀ᶠ M : ℝ in atTop,let H:=ℓ*Real.log M
    let r:=M^(-1/3+d)
    let K:=M^(1-c)
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {t : ℝ} (_ht : 0<t)
    (rp : 0<r) (k speed ξ mₛ E : ℝ),0<k → 3*K<k^3 →
    let I:=Icc (ξ-H/k) (ξ+H/k)
    let U:=physicalKSHeightSlope φ hφ t
    let m:=physicalTwoFlankCenter φ hφ r rp t
    let a:=physicalTwoFlankHalfJump φ hφ r rp t
    let A:=physicalTwoFlankAmplitude φ hφ r rp K t
    (∀ x∈I,∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) →
    (∀ x∈I,∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) →
    |m ξ-mₛ|≤E → |a ξ-k^3|≤E → E/k^3+M^(-s)≤1/4 →
    ∀ x∈I,|(m x-mₛ)/k^3|≤E/k^3+M^(-s) ∧ |A x/k^3-1|≤E/k^3+M^(-s) := by
  obtain ⟨B,bp,sample⟩:=separated_scale_receiver_strong_one_sample
  let e:=d-4*c/3-s
  have ep : 0<e:=by dsimp only [e];linarith only [room]
  have pay:=separated_scale_receiver_log_core ℓ 1 B e 0 1 lp (by norm_num) bp ep (by norm_num) (by linarith only [lp])
  filter_upwards [eventually_ge_atTop (1:ℝ),pay] with M hm p
  intro H r K φ hφ t ht rp k speed ξ mₛ E kp strong I U m a A left right me ae small x xx
  have vp:=zero_lt_one.trans_le hm
  have Kp : 0<K:=Real.rpow_pos_of_pos vp _
  have ap:=pow_pos kp 3
  have H1 : 1≤H:=p.1
  have h0:=zero_le_one.trans H1
  have h4 : H≤H^4:=by simpa only [pow_one] using (pow_le_pow_right₀ H1 (by decide : 1≤4))
  have p1 : B*H*M^(-e)≤1:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 bp) (Real.rpow_nonneg vp.le _)).trans p.2.2.1
  have p2:=mul_le_mul_of_nonneg_right p1 (Real.rpow_nonneg vp.le (-s))
  rw [mul_assoc,←Real.rpow_add vp,one_mul] at p2
  have expo : -e+-s=4*c/3-d:=by dsimp only [e];ring
  rw [expo] at p2
  have kv : K≤k^3:=by linarith only [Kp,strong]
  have sc:=(reverse_joint_matched_scale (d:=d) hm hc (by linarith only [room,hc,sp]) kp kv).1
  have zz : ξ∈I:=by exact ⟨by linarith only [div_nonneg h0 kp.le],by linarith only [div_nonneg h0 kp.le]⟩
  have dist : |x-ξ|≤H/k:=abs_le.mpr ⟨by linarith only [xx.1],by linarith only [xx.2]⟩
  have coeff : M/k^3*r⁻¹/k≤M/K*r⁻¹/k:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left vp.le Kp kv) (inv_nonneg.mpr rp.le)) kp.le
  let raw:=E+B*M*r⁻¹*|x-ξ|
  have rad : raw/k^3≤E/k^3+M^(-s):=by
    have d0:=mul_le_mul_of_nonneg_left dist (show 0≤B*M*r⁻¹ by positivity)
    have d1:=div_le_div_of_nonneg_right d0 ap.le
    have d2:=mul_le_mul_of_nonneg_left (coeff.trans sc) (mul_nonneg bp h0)
    dsimp only [raw];rw [add_div]
    apply add_le_add (le_refl _)
    calc
      _ ≤ _ := d1
      _ = (B*H)*(M/k^3*r⁻¹/k) := by ring
      _ ≤ _ := d2
      _ ≤ _ := p2
  have bound : raw≤k^3/4:=by
    have rr:=(div_le_iff₀ ap).mp (rad.trans small);linarith only [rr]
  have got:=sample ht rp kp Kp vp.le strong zz left right E me ae x xx
  exact ⟨(got.2.2 bound).1.trans rad,(got.2.2 bound).2.trans rad⟩

end KS.Stability
