import KS.Stability.SeparatedScales.ReceiverMidMaterial
import KS.Stability.SeparatedScales.ReceiverMidSpatial
import KS.Stability.SeparatedScales.ReceiverWeakInputs
import KS.Stability.FiniteIntervals.HLReceiverPointData
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Only the point jets use the fitted intermediate amplitude K. Both
moving physical flank windows need only the ordinary true parent cap. -/
theorem separated_scale_receiver_middle (C : ℝ) (cp : 0≤C) {c δ : ℝ} (hc : 0≤c) (c1 : c≤1)
    (gain : (3/10000000000+2/10000000000:ℝ)<4*c/3)
    (space : 4*c/3<δ) (time : c+(3/10000000000+2/10000000000:ℝ)<δ) (hs : δ≤1/3) :
    ∀ᶠ V : ℝ in atTop,∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {D α : ℝ}
    (p : HLProtectedReceiver φ hφ V D α),0≤D → ∀ {t x : ℝ},
    t∈Icc p.start p.finish → |x-p.center t|≤3*p.width →
    let K:=V^(1-c)
    (∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i (physicalKSHeightSlope φ hφ t) x|≤C*K^(1+(i:ℝ)/3)) →
    receiverWeakFlankPoint φ hφ c δ V t x := by
  let e : ℝ:=3/10000000000+2/10000000000
  have hd : 0≤δ:=by linarith only [hc,space]
  have h₀ : (0:ℝ)≤31/25:=by norm_num
  have h₁ : (31/25:ℝ)<5/4:=by norm_num
  have pos : (0:ℝ)<1-3*(5/4:ℝ)^4/20:=by norm_num
  obtain ⟨B,m,bp,m1,spat⟩:=separated_scale_receiver_mid_spatial h₀ h₁ pos cp hc space
  obtain ⟨F,fp,mat⟩:=separated_scale_receiver_mid_material h₀ h₁ pos cp
  have absorb (a b C : ℝ) (gap : a<b) : ∀ᶠ V : ℝ in atTop,C*V^a≤V^b/131072 := by
    filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop (sub_pos.mpr gap)).eventually (eventually_ge_atTop (131072*C))] with V vp big
    have H:=mul_le_mul_of_nonneg_right big (Real.rpow_nonneg vp.le a)
    rw [←Real.rpow_add vp,sub_add_cancel] at H
    linarith only [H]
  filter_upwards [eventually_ge_atTop m,absorb ((1-c)*(4/3)) (4/3-e) B (by dsimp only [e];linarith only [gain]),
    absorb ((1-c)*(2/3)) (2/3-e/2) B (by dsimp only [e];linarith only [gain]),
    absorb ((1-c)*(4/3)) (4/3-e) F (by dsimp only [e];linarith only [gain]),
    absorb (4/3+c-δ) (4/3-e) F (by dsimp only [e];linarith only [time])] with V high p4 p2 m4 mR
  intro φ hφ D α p D0 t x ht hx K jets
  let r:=V^(-1/3+δ)
  intro rp q U g loss
  have V1:=m1.trans high
  have vp:=zero_lt_one.trans_le V1
  have info:=finite_HL_receiver_point_data p V1 ht hx
  have tp : 0<t:=info.2.2.1.2.1.trans_le (sub_le_self _ (by positivity))
  have age : 1≤V^D:=Real.one_le_rpow V1 D0
  have prod : 1≤V^D*V:=one_le_mul_of_one_le_of_one_le age V1
  have w0 : 0≤p.width:=by linarith only [hx,abs_nonneg (x-p.center t)]
  have r1 : r≤1:=Real.rpow_le_one_of_one_le_of_nonpos V1 (by linarith only [hs])
  have close (y : ℝ) (dist : |x-y|≤2*r) : |physicalKSHeightSlope φ hφ t y-p.layer.speed|≤V:=by
    have pos:=abs_sub_le y x (p.center t)
    rw [abs_sub_comm y x] at pos
    have P:=p.foot t ht y (by linarith only [pos,dist,hx,r1,w0,prod])
    have H:=P.2.2 0 (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
    simpa only [mul_zero,add_zero] using H
  have bound (z : ℝ) (hz : z∈Icc (1:ℝ) 2) : |z|≤2:=by rw [abs_of_pos (zero_lt_one.trans_le hz.1)];exact hz.2
  have wings (v : ℝ) (hv : |v|=r) (y : ℝ) (hy : v⁻¹*(x-y)∈Icc (1:ℝ) 2) :
      |physicalKSHeightSlope φ hφ t y-p.layer.speed|≤V:=by
    apply close
    have vn : v≠0:=by intro z;rw [z,abs_zero] at hv;exact rp.ne' hv.symm
    have H:=mul_le_mul_of_nonneg_left (bound _ hy) (abs_nonneg v)
    rwa [←abs_mul,←mul_assoc,mul_inv_cancel₀ vn,one_mul,hv,mul_comm r] at H
  have L:=wings r (abs_of_pos rp)
  have R:=wings (-r) (by rw [abs_neg,abs_of_pos rp])
  have spat' := spat φ hφ tp x V p.layer.speed V1 high L R jets
  have mat' := mat φ hφ tp x V c δ p.layer.speed V1 hc c1 hd info.2.2.2 L R jets
  have g4 : K^(4/3:ℝ)=V^((1-c)*(4/3)):=(Real.rpow_mul vp.le _ _).symm
  have g2 : K^(2/3:ℝ)=V^((1-c)*(2/3)):=(Real.rpow_mul vp.le _ _).symm
  rw [←g4] at p4 m4
  rw [←g2] at p2
  have PP (b : ℝ) : V^b/131072≤V^b/65536:=by linarith only [Real.rpow_nonneg vp.le b]
  refine ⟨spat'.1.trans (p4.trans (PP _)),spat'.2.trans (p2.trans (PP _)),mat'.trans ?_⟩
  change F*(V^(4/3+c-δ)+K^(4/3:ℝ))≤V^(4/3-e)/65536
  linarith only [mR,m4]

end KS.Stability
