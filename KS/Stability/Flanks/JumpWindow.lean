import KS.Stability.Flanks.JumpPath
import KS.Stability.PhysicalSpace.TwoFlankWeight
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

theorem macro_flank_window_half_jump (φ:H1) (hφ:star (h1ToL2 φ)=h1ToL2 φ) {rad l u V:ℝ}
    (rp:0<rad) (large:1≤rad) (v1:1≤V) (s platform epoch:ℝ) (ap:0<s+l) (lu:l≤u) (Y:ℝ→ℝ)
    (lip:∀ a∈Icc l u,∀ b∈Icc l u,|Y a-Y b|≤V*|a-b|)
    (cap:∀ a∈Icc l u,∀ y,|y-(Y a+platform*(s+a-epoch))|≤2*rad →
      |physicalKSHeightSlope φ hφ (s+a) y-platform|≤V) :
    let A:=fun a=>physicalTwoFlankHalfJump φ hφ rad rp (s+a) (Y a+platform*(s+a-epoch))
    let C:=macroFlankJumpConstant*V^2/rad
    let c0:0≤C:=div_nonneg (mul_nonneg macroFlankJumpConstant_nonneg (sq_nonneg _)) rp.le
    LipschitzOnWith ⟨C,c0⟩ A (Icc l u) ∧ AbsolutelyContinuousOnInterval A l u ∧
      ∀ᵐ a:ℝ,a∈Icc l u → |deriv A a|≤C := by
  intro A C c0
  let Z:=fun t=>Y (t-s)
  have tr {t:ℝ} (ht:t∈Icc (s+l) (s+u)):t-s∈Icc l u:=⟨by linarith [ht.1],by linarith [ht.2]⟩
  have tr' {t:ℝ} (ht:t∈Icc l u):s+t∈Icc (s+l) (s+u):=⟨by linarith [ht.1],by linarith [ht.2]⟩
  have lin (t:ℝ) (ht:t∈Icc (s+l) (s+u)) (v:ℝ) (hv:v∈Icc (s+l) (s+u)):|Z t-Z v|≤V*|t-v|:=by
    simpa only [Z,sub_sub_sub_cancel_right] using lip _ (tr ht) _ (tr hv)
  let sample:=fun (r:ℝ) (hr:r≠0) a=>physicalKSFlankSample φ hφ
    (centeredLinearizedHeightKernel (physicalFlankKernel r hr) (Y a+platform*(s+a-epoch))) (s+a)
  have each (r:ℝ) (hr:r≠0) (eq:|r|=rad) (a:ℝ) (ha:a∈Icc l u) (b:ℝ) (hb:b∈Icc l u):
      |sample r hr a-sample r hr b|≤C*|a-b|:=by
    have foot (t:ℝ) (ht:t∈Icc (s+l) (s+u)) (y:ℝ) (hy:r⁻¹*(Z t+platform*(t-epoch)-y)∈Icc (1:ℝ) 2):
        |physicalKSHeightSlope φ hφ t y-platform|≤V := by
      let z:=Z t+platform*(t-epoch)
      have norm : |r⁻¹*(z-y)|≤2:=by rw [abs_of_nonneg (zero_le_one.trans hy.1)];exact hy.2
      have mul:=mul_le_mul_of_nonneg_left norm (abs_nonneg r)
      rw [abs_mul,abs_inv,←mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr hr),one_mul,eq,mul_comm rad] at mul
      have T:=cap (t-s) (tr ht) y
      rw [add_sub_cancel] at T
      apply T;exact (abs_sub_comm ..).trans_le mul
    have M:=macro_flank_sample_path_lip φ hφ hr (eq.ge.trans' large) v1 ap (by linarith) platform epoch Z lin foot
    have H:=M.dist_le_mul (s+a) (tr' ha) (s+b) (tr' hb)
    let F:=fun t=>physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel r hr) (Z t+platform*(t-epoch))) t
    change |F (s+a)-F (s+b)|≤(macroFlankJumpConstant*V^2/|r|)*|(s+a)-(s+b)| at H
    simpa only [F,Z,add_sub_cancel_left,add_sub_add_left_eq_sub,eq,sample,C] using H
  have L:LipschitzOnWith ⟨C,c0⟩ A (Icc l u):=by
    apply LipschitzOnWith.of_dist_le_mul;intro a ha b hb
    let F:=sample rad rp.ne';let G:=sample (-rad) (neg_ne_zero.mpr rp.ne')
    have f:=each rad rp.ne' (abs_of_pos rp) a ha b hb
    have g:=each (-rad) (neg_ne_zero.mpr rp.ne') (by rw [abs_neg,abs_of_pos rp]) a ha b hb
    change |F a-F b|≤C*|a-b| at f;change |G a-G b|≤C*|a-b| at g
    change |(F a-G a)/2-(F b-G b)/2|≤C*|a-b|
    rw [show (F a-G a)/2-(F b-G b)/2=((F a-F b)-(G a-G b))/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_sub (F a-F b) (G a-G b),f,g]
  refine ⟨L,?_,?_⟩
  · rw [←uIcc_of_le lu] at L;exact L.absolutelyContinuousOnInterval
  · filter_upwards [Measure.ae_ne (volume:Measure ℝ) l,Measure.ae_ne (volume:Measure ℝ) u] with a nl nu
    intro ha
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds (lt_of_le_of_ne ha.1 nl.symm) (lt_of_le_of_ne ha.2 nu)) L

end KS.Stability
