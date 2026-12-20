import KS.Stability.SeparatedScales.PolylogGlobalReentryPoint
import KS.Stability.SeparatedScales.PolylogReentryTerminalScale
import KS.Stability.SeparatedScales.PolylogReentryHistory
import KS.Stability.FiniteIntervals.HLReentryFirstStop
open Filter Real Set MeasureTheory Finset
namespace KS.Stability
/-- Uniform in the physical solution, endpoint and spatial location.
A fixed subquadratic unit-ball mass gain rules out any late point of
size greater than one quarter of the frozen background. -/
theorem polylog_first_mass_to_point (K : ℝ) (kp : 0<K) :
    ∀ᶠ M : ℝ in atTop, ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (b x : ℝ), 4≤b →
    (∀ s∈Icc 1 b,∀ z,|physicalKSHeightSlope φ hφ s z|≤M) →
    (∀ s∈Icc (b-1/2) b,∀ z,(∫ y in z-1..z+1,(physicalKSHeightSlope φ hφ s y)^2)≤(K*M^(599/1500:ℝ))^5) →
    |physicalKSHeightSlope φ hφ b x|≤M/4 := by
  obtain ⟨C,c,C1,cp,c1,rule⟩ := local_true_parent_contraction
  let d := min (1/4:ℝ) (c^100)
  have dp : 0<d := lt_min (by norm_num) (pow_pos cp _)
  have d4 : d≤1/4 := min_le_left .. 
  let l := c*d^5
  have lp : 0<l := mul_pos cp (pow_pos dp _)
  have l5 : l≤d^5 := by dsimp only [l]; exact mul_le_of_le_one_left (pow_nonneg dp.le _) c1
  obtain ⟨F,η,F1,ep,parent⟩ := rule d dp (by linarith)
  let G := max F (d*l)⁻¹
  have fp : 0<G := zero_lt_one.trans_le (F1.trans (le_max_left ..))
  have dl := mul_pos dp lp
  have dl1 : d*l<1 := by
    have := l5.trans (pow_le_one₀ dp.le (show d≤1 by linarith))
    nlinarith only [mul_le_mul_of_nonneg_left this dp.le,d4]
  obtain ⟨J,J1,prop⟩ := polylog_global_reentry_point
  have jp := zero_lt_one.trans_le J1
  let δ := min 1 (1/(256*J))
  have δp : 0<δ := lt_min zero_lt_one (by positivity)
  have δ1 : δ≤1 := min_le_left .. 
  have δfee : δ*(256*J)≤1 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have tend := (tendsto_rpow_atTop (show (0:ℝ)<599/1500 by norm_num)).const_mul_atTop kp
  have tight := polylog_reentry_terminal_scale (F:=G) dp cp kp δp (min_le_right ..)
  have hist := tend.eventually (polylog_reentry_history dp (by linarith only [d4]) lp l5 ep)
  have small := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/3 by norm_num)).eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ),tend.eventually (eventually_ge_atTop G),tight,hist,small] with M mp big price history rh
  intro φ hφ b x b4 cap first
  let B := K*M^(599/1500:ℝ)
  let r := M^(-(1/3:ℝ))
  have rp : 0<r := Real.rpow_pos_of_pos mp _
  have half : r≤1/2 := rh.le
  have r1 : r^2≤1 := pow_le_one₀ rp.le (by linarith)
  have past : 1≤b-1/2-4*r^4 := by nlinarith only [pow_le_pow_left₀ rp.le half 4,b4]
  have r3 : r^3=M⁻¹ := by dsimp only [r]; rw [←Real.rpow_mul_natCast mp.le]; norm_num; exact Real.rpow_neg_one M
  have bp : 0<B := fp.trans_le big
  obtain ⟨n,_,lo,hi,prior⟩ := finite_HL_reentry_first_stop dl dl1 fp big
  let k := d^n*(r*B)
  have kpos : 0<k := mul_pos (pow_pos dp n) (mul_pos rp bp)
  have kd : k≤δ := price n hi.le
  have k1 := kd.trans δ1
  have k5 : k^5≤δ := (pow_le_of_le_one kpos.le k1 (by decide : 5≠0)).trans kd
  have bn : 1≤(d*l)^n*B := by
    have h := mul_le_mul_of_nonneg_left (le_max_right F (d*l)⁻¹) dl.le
    rw [mul_inv_cancel₀ dl.ne'] at h
    exact h.trans lo
  obtain ⟨anti,clock⟩ := history r rp
  have actual := prop C1 dp lp parent φ hφ b x r B n rp r1 (zero_lt_one.trans_le past) bp
    (fun s hs z => by rw [r3,inv_inv]; exact cap s ⟨past.trans hs.1,hs.2⟩ z)
    first (fun i hi => ⟨(le_max_left ..).trans (prior i hi),anti i⟩) (clock n)
    ((one_le_div kpos).mpr (k1.trans bn))
  change |r^3*physicalKSHeightSlope φ hφ b x|^3≤4*J*k^5 at actual
  have high : |r^3*physicalKSHeightSlope φ hφ b x|≤1/4 := by
    by_contra! h
    have := pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤1/4) (by decide : 3≠0)
    nlinarith only [this,actual,δfee,mul_le_mul_of_nonneg_left k5 jp.le]
  rw [r3,abs_mul,abs_of_pos (inv_pos.mpr mp),←div_eq_inv_mul] at high
  linarith only [(div_le_iff₀ mp).mp high]

end KS.Stability