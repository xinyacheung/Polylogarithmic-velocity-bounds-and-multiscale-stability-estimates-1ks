import KS.Stability.SeparatedScales.ReceiverClockPrecision
import KS.Stability.FiniteIntervals.HLReceiverPointData
open Set Filter
namespace KS.Stability

/-- A single actual receiver at the observation time supplies the native
Galilean rectangle and its entire normalized fit core. The laboratory
objective cutoff may see any point in the protected strip of this receiver. -/
theorem separated_scale_receiver_clock_room
    {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {M D α t X ξ m k L g θ Z : ℝ}
    (p : HLProtectedReceiver φ hφ M D α) (ht : t∈Icc p.start p.finish)
    (hx : |X-p.center t|≤3*p.width) (M1 : 1≤M) (d0 : 0≤D)
    (near : |ξ-X|≤M^D*M) (mid : |m-p.layer.speed|≤M) (kp : 0<k)
    (_lp : 0≤L) (len : L/k≤1) (ratio : M/k^3≤16*M^g) (loss : g≤3*θ)
    (θ0 : 0≤θ) (Zp : 0≤Z) (χ : ℝ→ℝ) (support : ∀ x,χ x≠0 → |x-X|≤4*(M^D)*M) :
    let j:=p.layer
    let r:=M^(-(1/3:ℝ))
    let loc:=fun y=>ξ+k⁻¹*y
    let τ:=M^(-3*θ)
    0<t-4*r^4 ∧
    (∀ s∈Icc (t-4*r^4) t,∀ z∈Icc (j.u-8*r) (j.v+8*r),
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch s z|≤(r^3)⁻¹) ∧
    (∀ y∈Icc (-L) L,loc y-j.speed*(t-j.epoch)∈Icc j.u j.v) ∧
    (∀ y, |y|≤L ∨ χ (loc y)≠0 →
       |physicalKSHeightSlope φ hφ t (loc y)-m|/k^3+Z≤(32+Z)/τ) := by
  intro j r loc τ
  obtain ⟨past,_,_,inner,cap⟩:=p.room t ht X hx
  have vp:=zero_lt_one.trans_le M1
  have G:=Real.one_le_rpow M1 d0
  have A1:=one_le_mul_of_one_le_of_one_le G M1
  have A0:=zero_le_one.trans A1
  have ap : 0<j.age:=by rw [p.age];exact Real.rpow_pos_of_pos vp _
  have age := ap.le
  have rp : 0<r:=Real.rpow_pos_of_pos vp _
  have r3 : r^3=M⁻¹:=by
    dsimp only [r];rw [←Real.rpow_natCast _ 3,←Real.rpow_mul vp.le];norm_num [Real.rpow_neg_one]
  have small (y:ℝ) (hy:|y|≤L) : |loc y-X|≤4*(M^D)*M:=by
    have a : |loc y-ξ|≤1:=by
      dsimp only [loc];rw [add_sub_cancel_left,abs_mul,abs_of_pos (inv_pos.mpr kp)]
      exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr kp.le)).trans (by simpa only [div_eq_inv_mul] using len)
    nlinarith only [abs_sub_le (loc y) ξ X,a,near,A1]
  have inside (x:ℝ) (h:|x-X|≤4*(M^D)*M) : x-j.speed*(t-j.epoch)∈Icc j.u j.v:=by
    obtain ⟨lo,hi⟩:=inner
    change j.u+8*j.age*M<X-j.speed*(t-j.epoch) at lo
    change X-j.speed*(t-j.epoch)<j.v-8*j.age*M at hi
    have eq : j.age=M^D:=p.age
    rw [eq] at lo hi
    obtain ⟨hl,hu⟩:=abs_le.mp h
    constructor <;> nlinarith only [hl,hu,lo,hi,A0]
  have tp : 0<t-4*r^4:=by change 0<t-j.age-4*r^4 at past;linarith
  have cap' (s:ℝ) (hs:s∈Icc (t-4*r^4) t) (z:ℝ) (hz:z∈Icc (j.u-8*r) (j.v+8*r)) :=
    cap s ⟨by change t-j.age-4*r^4≤s;linarith only [hs.1,age],hs.2⟩ z hz
  refine ⟨tp,fun s hs z hz=>by rw [r3,inv_inv];exact cap' s hs z hz,
    fun y hy=>inside _ (small _ (abs_le.mpr hy)),?_⟩
  intro y hy
  have loccap:=inside (loc y) (hy.elim (small y) (support _))
  have raw:=cap' t ⟨sub_le_self _ (by positivity),le_rfl⟩ _ (show loc y-j.speed*(t-j.epoch)∈Icc (j.u-8*r) (j.v+8*r) from
    ⟨by linarith only [loccap.1,rp],by linarith only [loccap.2,rp]⟩)
  simp only [j,physicalKSGalileanVelocity,sub_add_cancel] at raw
  have mid': |j.speed-m|≤M:=by rwa [abs_sub_comm]
  have ud : |physicalKSHeightSlope φ hφ t (loc y)-m|≤2*M:=by
    linarith only [abs_sub_le (physicalKSHeightSlope φ hφ t (loc y)) j.speed m,mid',raw]
  have ud':=div_le_div_of_nonneg_right ud (pow_nonneg kp.le 3)
  rw [mul_div_assoc] at ud'
  have cmp:=Real.rpow_le_rpow_of_exponent_le M1 loss
  have liftZ:=mul_le_mul_of_nonneg_left (Real.one_le_rpow M1 (by linarith only [θ0] : 0≤3*θ)) Zp
  dsimp only [τ];rw [show -3*θ= -(3*θ) by ring,Real.rpow_neg vp.le,div_inv_eq_mul]
  nlinarith only [ud',ratio,cmp,liftZ]

end KS.Stability

