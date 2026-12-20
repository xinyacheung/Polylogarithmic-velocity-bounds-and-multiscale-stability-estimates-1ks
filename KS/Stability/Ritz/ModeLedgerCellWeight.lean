import KS.Stability.Ritz.ModeLedgerRowTransfer
import KS.Stability.Ritz.FiniteSourceFields
import KS.Stability.Ritz.WeightLipschitz
import KS.Stability.FiniteIntervals.HLTrueSeriesTailCap

open Set Metric Complex
namespace KS.Stability.RitzModeLedger

theorem physical_weight_floor {r ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19)
    (rl : 99/100≤r) (ru : r≤1) (rt : r^3+ε*r=1)
    {p : ℝ×ℝ} (hp : p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ)) :
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let ζ := shotArg p
    let U := fun x => -1+(∑' n,shockSpatialLayer ε z ζ 0 n x).re
    let w := fun x => 1-3/20*(U x)^4
    let l := fun (i:ℕ) => (ritzFiniteEval z (RitzFiniteFields.wt ε z ζ) ((i:ℝ)/128+1/256)).re - 1/125
    (∀ i<4096, 0.62≤l i ∧ ∀ x∈Icc ((i:ℝ)/128) (((i:ℝ)+1)/128), l i≤w x) ∧
    ∀ x≥32,w x≥0.62 := by
  intro z ζ U w l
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
  have slope (x : ℝ) (hx : x∈Ici 0) : ‖G x‖≤101/64 := by
    rw [Real.norm_eq_abs]
    exact ritz_wave_slope_cap ε z ζ z0 capZ disk hm x hx
  constructor
  · intro i hi
    let m : ℝ := (i:ℝ)/128+1/256
    have mp : 0≤m := by dsimp [m];positivity
    let W := fun (A:ℝ → ℂ → ℂ → RitzCoeffs) x => (ritzFiniteEval z (A ε z ζ) x).re
    let F := RitzFiniteFields.channel ((i:ℝ)/128)
      (W RitzFiniteFields.t0) (W RitzFiniteFields.t1) (W RitzFiniteFields.wt)
    obtain ⟨a,ok,err⟩ := physical_field_error ep small rl ru rt hp ⟨i,hi⟩
    have R := row_transfer ⟨i,hi⟩ false a F ok err
    have Wnear := R.2.2.2.1
    change |l i-ritzNominal (nominalRow false i).w|≤5/10^9 at Wnear
    have w0 := (nominal_row_bounds false ⟨i,hi⟩).2.1
    have low : 0.62≤l i := by linarith only [w0,(abs_le.mp Wnear).1]
    refine ⟨low,?_⟩
    intro x hx
    apply ritz_cell_weight_floor (u:=U x) (v:=U m) (by linarith only [low] : 62/100≤l i)
    · have J := RitzFiniteFields.finite_weight_at_argument ep small rl ru rt p hp m mp
      have expcap : Real.exp (-33*z.re*m) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg z0 mp])
      change |(1-3/20*(U m)^4)-(l i+1/125)|≤1/10^7
      dsimp only [l]; rw [sub_add_cancel]
      exact J.trans ((mul_le_mul_of_nonneg_left expcap (by positivity)).trans (by norm_num))
    · have x0 : x∈Ici 0 := le_trans (by positivity : 0≤(i:ℝ)/128) hx.1
      have L := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le du slope mp x0
      rw [Real.norm_eq_abs,Real.norm_eq_abs] at L
      have d : |x-m|≤1/256 := by
        dsimp only [m]; exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
      exact L.trans ((mul_le_mul_of_nonneg_left d (by norm_num)).trans_eq (by ring))
  · intro x hx
    have H := (Complex.abs_re_le_norm _).trans
      (finite_HL_true_series_tail_cap ep sm rl ru rt ζ disk x (by linarith) 0 (by decide))
    have L := Real.add_one_le_exp (x/6)
    have E : 30≤Real.exp (x/3) := by
      rw [show x/3=x/6+x/6 by ring,Real.exp_add]
      have B : 6≤Real.exp (x/6) := by linarith
      nlinarith only [mul_nonneg (sub_nonneg.mpr B) (show 0≤Real.exp (x/6)+6 by positivity)]
    rw [show -(1/3:ℝ)*x= -(x/3) by ring,Real.exp_neg] at H
    have J : 6*(Real.exp (x/3))⁻¹ ≤ 1/5 := by
      rw [←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      linarith
    have Q := H.trans J
    have B : |U x|≤6/5 := (abs_add_le ..).trans (by norm_num;linarith only [Q])
    have Z := pow_le_pow_left₀ (abs_nonneg _) B 4
    rw [show |U x|^4=(U x)^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]] at Z
    dsimp only [w];nlinarith only [Z]

end KS.Stability.RitzModeLedger