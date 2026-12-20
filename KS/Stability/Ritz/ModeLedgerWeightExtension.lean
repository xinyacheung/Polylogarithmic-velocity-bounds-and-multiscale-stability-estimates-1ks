import KS.Stability.Ritz.ModeLedgerCellWeight
open Set Metric Complex MeasureTheory
namespace KS.Stability.RitzModeLedger
theorem actual_weight_extension {r ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19)
    (rl : 99/100≤r) (ru : r≤1) (rt : r^3+ε*r=1)
    {p : ℝ×ℝ} (hp : p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ)) :
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let ζ := shotArg p
    let U := fun x => -1+(∑' n,shockSpatialLayer ε z ζ 0 n x).re
    let w := fun x => 1-3/20*(U x)^4
    ∃ W : ℝ → ℝ, Continuous W ∧ (∀ x≥0,W x=w x) ∧ ∀ x, |W x| ≤ 362 := by
  intro z ζ U w
  have sm : ε≤1/100 := small.trans (by norm_num)
  obtain ⟨s,sl,su,st,hm⟩ := shock_series_true_all_degrees ep sm
  have same := ShotIntegerCertificate.shot_root_unique ep
    (show 0≤r by linarith) (show 0≤s by linarith) rt st
  subst s
  have disk := (ShotIntegerCertificate.whole_arg
    (show p∈closedBall ShotIntegerCertificate.centerP (shotR:ℝ) from
      (Metric.closedBall_subset_closedBall (by norm_num [shotR])) hp)).2.le
  have hz:=Complex.sq_norm z
  change ‖z‖^2=r/2*(r/2)+(Real.sqrt (3*r^2+4*ε)/2)*(Real.sqrt (3*r^2+4*ε)/2) at hz
  have capZ : ‖z‖≤1.01 := by
    nlinarith only [hz,Real.sq_sqrt (show 0≤3*r^2+4*ε by positivity),sm,
      mul_nonneg (sub_nonneg.mpr ru) (show 0≤1+r by linarith),norm_nonneg z]
  have z0 : 0≤z.re := by change 0≤r/2;linarith
  have z1 : z.re≤1 := by change r/2≤1;linarith
  let G := fun x => (∑' n,shockSpatialLayer ε z ζ 1 n x).re
  have du (x : ℝ) (hx : x∈Ici 0) : HasDerivWithinAt U (G x) (Ici 0) x := by
    have H := (shock_series_smooth_jets ε z ζ z0 z1 capZ disk hm 0 x
      (show x∈Ioi (-Real.log 2) by change -Real.log 2 < x;have h := Real.log_pos (by norm_num : (1:ℝ)<2);have x0 : 0≤x := hx;linarith)).2
    have J := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x H).const_add (-1)
    exact J.hasDerivWithinAt
  have uc : ContinuousOn U (Ici 0) := fun x hx => (du x hx).continuousWithinAt
  have wc : ContinuousOn w (Ici 0) := continuousOn_const.sub (continuousOn_const.mul (uc.pow 4))
  refine ⟨fun x => w (max 0 x),wc.comp_continuous (continuous_const.max continuous_id)
    (fun x : ℝ => (show (0:ℝ)≤max 0 x from le_max_left 0 x)),fun x hx => congrArg w (max_eq_right hx),?_⟩
  intro x
  let y := max 0 x
  have y0 : 0≤y := le_max_left _ _
  have B := (Complex.abs_re_le_norm _).trans (finite_HL_true_series_tail_cap ep sm rl ru rt ζ disk y y0 0 (by decide))
  have J := Real.exp_le_one_iff.mpr (show -(1/3:ℝ)*y≤0 by linarith)
  have bu : |U y|≤7 := (abs_add_le ..).trans (by norm_num;linarith only [B,J])
  have Z := pow_le_pow_left₀ (abs_nonneg _) bu 4
  rw [show |U y|^4=(U y)^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]] at Z
  change |1-3/20*(U y)^4|≤362
  exact abs_le.mpr ⟨by linarith only [Z],by nlinarith only [sq_nonneg ((U y)^2)]⟩
end KS.Stability.RitzModeLedger