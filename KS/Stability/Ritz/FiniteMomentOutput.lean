import KS.Stability.Ritz.MomentVerified7
import KS.Stability.Ritz.ModeSlotSound
import KS.Stability.Ritz.FiniteTailMode
open Complex Metric
namespace KS.Stability.ShotIntBox
theorem ritz_quotients_hold {r ε : ℝ} (e0 : 0≤ε) (eu : ε≤1/10^19) (rl : 99/100≤r) (ru : r≤1) (rt : r^3+ε*r=1)
    {u : ℝ×ℝ} (hu : u∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    {n k : ℕ} (hn : n≤32) (hk : k≤n) (q : RitzMomentQuotients) (ok : validMoments n k q=true) :
    let z : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let b:=ritzRate z n k
    let V:=ritzPotentialModes ε z (shotArg u) n k
    let D:=ritzSecondModes ε z (shotArg u) n k
    q.v1.Holds (V/b) ∧ q.v2.Holds (V/b^2) ∧ q.v3.Holds (V/b^3) ∧ q.d1.Holds (D/b) := by
  intro z b V D
  have B:=ritzMode_holds e0 eu rl ru rt n k
  obtain ⟨v,d⟩:=ritzTruncated_holds e0 eu rl ru rt hu hn hk
  simp only [validMoments,Bool.and_eq_true] at ok
  have r1:=holds_residual v B ok.1.1.1
  have r2:=holds_residual r1 B ok.1.1.2
  have r3:=holds_residual r2 B ok.1.2
  refine ⟨r1,?_,?_,holds_residual d B ok.2⟩
  · convert r2 using 1; ring
  · convert r3 using 1; ring
theorem ritz_exp_slots {r ε : ℝ} (e0 : 0≤ε) (eu : ε≤1/10^19) (rl : 99/100≤r) (ru : r≤1) (rt : r^3+ε*r=1)
    (n k : ℕ) (hn : n≤32) (hk : k≤n) :
    let z : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let b:=ritzRate z n k
    ‖z‖≤101/100 →
    (ritzOsc n k).Holds (Complex.exp (-b/128)) ∧
    ∀ j : ℕ,(ritzCellMoment n k j).Holds ((∫ t : ℝ in 0..1,(t:ℂ)^j*Complex.exp ((-b/128)*t))/128^(j+1)) := by
  intro z b zcap
  have B:=ritzMode_holds e0 eu rl ru rt n k
  have B128 : (scale (ritzMode n k) (-1) 128).Holds (-b/128) := by simpa [b,z] using scale_holds B (-1) 128 (by decide)
  have size : ‖-b/128‖≤13/50 := by
    rw [norm_div,norm_neg];norm_num
    have H:=ritz_bin_rate_norm z hk zcap
    have N : (n:ℝ)≤32 := by exact_mod_cast hn
    dsimp only [b];linarith
  refine ⟨exp25_holds B128 size,?_⟩
  intro j
  simpa only [ritzCellMoment,Int.cast_one,one_mul,Int.cast_pow,Int.cast_ofNat] using scale_holds (moment25_holds B128 size j) 1 (128^(j+1)) (by positivity)
theorem ritz_weight_slot {r ε : ℝ} (e0 : 0≤ε) (eu : ε≤1/10^19) (rl : 99/100≤r) (ru : r≤1) (rt : r^3+ε*r=1)
    {u : ℝ×ℝ} (hu : u∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    {n k : ℕ} (hn : n≤32) (hk : k≤n) :
    let z : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let b:=ritzRate z n k
    let p:=ritzBinPower (ritzSeriesEntry ε z (shotArg u)) 4 n k
    ‖z‖≤101/100 → (ritzW n k).Holds (((if n=0 then 1 else 0)-(3/20:ℂ)*p)*Complex.exp (-b/256)):=by
  intro z b p cap
  have B:=ritzMode_holds e0 eu rl ru rt n k
  have H:=RitzCauchyData.actual_power_boxes e0 eu rl ru rt hu 4 (by decide) n hn k hk
  have arg : (scale (ritzMode n k) (-1) 256).Holds (-b/256):=by simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,Int.cast_ofNat] using scale_holds B (-1) 256 (by decide)
  have size:‖-b/256‖≤13/50:=by
    rw [norm_div,norm_neg]
    have K:=ritz_bin_rate_norm z hk cap
    have N : (n:ℝ)≤32:=by exact_mod_cast hn
    norm_num;dsimp only [b];linarith
  have w:=holds_add (holds_whole (if n=0 then 1 else 0)) (scale_holds H (-3) 20 (by decide))
  apply holds_mul _ (exp25_holds arg size)
  change ((whole (if n=0 then 1 else 0)).add ((RitzCauchyData.powers 4 n k).scale (-3) 20)).Holds _
  convert w using 1; split_ifs <;> push_cast <;> ring
/-- Each complex coefficient here precedes the cell-index phase. The
zeroth frequency is handled by the separately verified zero entries. -/
theorem ritz_xyz_slots {r ε : ℝ} (e0 : 0≤ε) (eu : ε≤1/10^19) (rl : 99/100≤r) (ru : r≤1) (rt : r^3+ε*r=1)
    {u : ℝ×ℝ} (hu : u∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    {n k : ℕ} (hn : n≤32) (hk : k≤n) (q : RitzMomentQuotients) (ok : validMoments n k q=true) :
    let z : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let b:=ritzRate z n k
    let V:=ritzPotentialModes ε z (shotArg u) n k
    let D:=ritzSecondModes ε z (shotArg u) n k
    let m:=fun j : ℕ=>(∫ t : ℝ in 0..1,(t:ℂ)^j*Complex.exp ((-b/128)*t))/128^(j+1)
    let T0:=2*(V/b^3)+D/b
    let T1:=V/b^2
    ‖z‖≤101/100 → (ritzX q n k).Holds (T0*m 0+T1*m 1) ∧ (ritzY q n k).Holds (T1*m 0) ∧
      (ritzZ q n k).Holds (256*(T0*m 1)+128*(T1*m 2)):=by
  intro z b V D m T0 T1 cap
  obtain ⟨_,v2,v3,d1⟩:=ritz_quotients_hold e0 eu rl ru rt hu hn hk q ok
  have M:=(ritz_exp_slots e0 eu rl ru rt n k hn hk cap).2
  have A:=(holds_add (scale_holds v3 2 1 (by decide)) d1)
  have J:((scale q.v3 2 1).add q.d1).Holds T0:=by simpa only [Int.cast_ofNat,Int.cast_one,div_one,T0] using A
  refine ⟨holds_add (holds_mul J (M 0)) (holds_mul v2 (M 1)),holds_mul v2 (M 0),?_⟩
  have m1 : (ritzCellMoment n k 1).Holds (m 1) := M 1
  have m2 : (ritzCellMoment n k 2).Holds (m 2) := M 2
  have v2t : q.v2.Holds T1 := v2
  unfold ritzZ
  simpa only [Int.cast_ofNat,Int.cast_one,div_one] using holds_add (scale_holds (holds_mul J m1) 256 1 (by decide)) (scale_holds (holds_mul v2t m2) 128 1 (by decide))
/-- Exact complex coefficients. The phase at the left endpoint is common
to all four channels; the weight itself is sampled at the midpoint. -/
noncomputable def physicalCoefficients (ε:ℝ) (z ζ:ℂ) (n k:ℕ) : Fin 4→ℂ:=
  let b:=ritzRate z n k
  let V:=ritzPotentialModes ε z ζ n k
  let D:=ritzSecondModes ε z ζ n k
  let T0:=2*(V/b^3)+D/b
  let T1:=V/b^2
  let m:=fun j:ℕ=>∫ x:ℝ in 0..(1/128:ℝ),(x:ℂ)^j*Complex.exp (-b*x)
  let p:=ritzBinPower (ritzSeriesEntry ε z ζ) 4 n k
  ![T0*m 0+T1*m 1,T1*m 0,256*(T0*m 1)+128*(T1*m 2),
    ((if n=0 then 1 else 0)-(3/20:ℂ)*p)*Complex.exp (-b/256)]
theorem ritz_stored_coefficients {r ε:ℝ} (e0:0≤ε) (eu:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    {u:ℝ×ℝ} (hu:u∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    (n:ℕ) (hn:n≤32) (k:Fin (n+1)) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let b:=ritzRate z n k.val
    let a:=RitzMomentRows.storedMoment n k.val
    let c:=physicalCoefficients ε z (shotArg u) n k.val
    a.osc.Holds (Complex.exp (-b/128)) ∧ ∀ j:Fin 4,(![a.x,a.y,a.z,a.w] j).Holds (c j):=by
  intro z b a c
  have hk:k.val≤n:=Nat.le_of_lt_succ k.isLt
  have sc:=Real.sq_sqrt (show 0≤3*r^2+4*ε by positivity)
  have hz:=Complex.sq_norm z
  change ‖z‖^2=r/2*(r/2)+(Real.sqrt (3*r^2+4*ε)/2)*(Real.sqrt (3*r^2+4*ε)/2) at hz
  have zcap : ‖z‖≤101/100:=by nlinarith only [hz,sc,eu,mul_nonneg (sub_nonneg.mpr ru) (show 0≤1+r by linarith),norm_nonneg z]
  obtain ⟨osc,wt,rows⟩:=RitzMomentRows.storedMoment_checked n hn k
  have O:=(ritz_exp_slots e0 eu rl ru rt n k.val hn hk zcap).1
  have W:=ritz_weight_slot e0 eu rl ru rt hu hn hk zcap
  refine ⟨by rw [osc];exact O,?_⟩
  have Wc:a.w.Holds (c 3):=by rw [wt];exact W
  by_cases zero:n=0
  · have ks:k.val=0:=by omega
    rw [ite_eq_left zero] at rows
    have b0:b=0:=by simp [b,ritzRate,zero,ks]
    obtain ⟨x,y,zr⟩:=rows
    have Q0:(whole 0).Holds (0:ℂ):=by simpa only [Int.cast_zero] using holds_whole 0
    have C0:c 0=0 ∧ c 1=0 ∧ c 2=0:=by
      simp [c,physicalCoefficients,show ritzRate z n k.val=0 from b0]
    intro j;fin_cases j
    · change a.x.Holds (c 0);rw [x,C0.1];exact Q0
    · change a.y.Holds (c 1);rw [y,C0.2.1];exact Q0
    · change a.z.Holds (c 2);rw [zr,C0.2.2];exact Q0
    · exact Wc
  · rw [ite_eq_right zero] at rows
    obtain ⟨ok,x,y,zr⟩:=rows
    obtain ⟨sx,sy,sz⟩:=ritz_xyz_slots e0 eu rl ru rt hu hn hk a.q ok zcap
    simp_rw [ritz_physical_cell_moment] at sx sy sz
    intro j;fin_cases j
    · change a.x.Holds (c 0);rw [x];exact sx
    · change a.y.Holds (c 1);rw [y];exact sy
    · change a.z.Holds (c 2);rw [zr];exact sz
    · exact Wc
theorem ritz_stored_physical_cells {r ε:ℝ} (e0:0≤ε) (eu:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    {u:ℝ×ℝ} (hu:u∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    (n:ℕ) (hn:n≤32) (k:Fin (n+1)) (i:ℕ) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let b:=ritzRate z n k.val
    let ξ:=shotArg u
    let a:=RitzMomentRows.storedMoment n k.val
    let c:=physicalCoefficients ε z ξ n k.val
    let phase:=Complex.exp (-b/128)
    let L:ℝ:=i/128
    let V:=ritzPotentialModes ε z ξ n k.val
    let D:=ritzSecondModes ε z ξ n k.val
    let T0:=2*(V/b^3)+D/b
    let T1:=V/b^2
    let W:ℂ:=(if n=0 then 1 else 0)-(3/20:ℂ)*ritzBinPower (ritzSeriesEntry ε z ξ) 4 n k.val
    let osc:=fun t:ℝ=>Complex.exp (-b*((L+t:ℝ):ℂ))
    let source:Fin 4→ℂ:=![(∫ t:ℝ in 0..(1/128:ℝ),(T0+t*T1)*osc t),(∫ t:ℝ in 0..(1/128:ℝ),T1*osc t),
      256*(∫ t:ℝ in 0..(1/128:ℝ),(t:ℂ)*T0*osc t)+128*(∫ t:ℝ in 0..(1/128:ℝ),(t:ℂ)^2*T1*osc t),
      W*Complex.exp (-b*((L+1/256:ℝ):ℂ))]
    a.osc.Holds phase ∧ ‖phase‖≤1 ∧ ∀ j:Fin 4,(![a.x,a.y,a.z,a.w] j).Holds (c j) ∧ phase^i*c j=source j:=by
  intro z b ξ a c phase L V D T0 T1 W osc source
  obtain ⟨step,box⟩:=ritz_stored_coefficients e0 eu rl ru rt hu n hn k
  have P:=ritz_physical_cell_phase z (Nat.le_of_lt_succ k.isLt) (by change 0≤r/2;linarith) (n:=n)
  have ex:phase^i=Complex.exp (-b*(L:ℂ)):=by dsimp only [L];push_cast;exact P.2 i
  obtain ⟨X,Y,Z,Q⟩:=ritz_physical_channel_integrals b T0 T1 W L
  refine ⟨step,P.1,?_⟩
  intro j;refine ⟨box j,?_⟩
  rw [ex];fin_cases j
  · exact X
  · exact Y
  · exact Z
  · exact Q
end KS.Stability.ShotIntBox
