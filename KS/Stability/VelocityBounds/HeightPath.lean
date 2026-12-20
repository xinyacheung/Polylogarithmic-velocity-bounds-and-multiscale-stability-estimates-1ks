import KS.Stability.SeparatedScales.PolylogStrictPairReduction
import KS.Stability.PhysicalSpace.FlankSamplingTime
import KS.Stability.Estimates.NaturalTimeAmplitude
import KS.Stability.MildFiniteStability

/-!
# Short-time comparison and height oscillation

A sharper Hopf–Lax error estimate gives a gain in the oscillation of the
normalized height. The local mass estimate in the next module uses this
gain to bound the physical velocity, twice the slope of the height.
-/

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal Topology

namespace KS.Stability.VelocityBounds

/-- With L = 1/r ≥ 1, absorb log (2 + 2L) into 64 L^(11/650).
The physical error exponent is 2/3 + (661/1300)/3 = 1087/1300. -/
theorem short_residual_powers (r : ℝ) (rp : 0<r) (r1 : r≤1) :
    Real.sqrt (2*r⁻¹*Real.log (2+2*r⁻¹))+2*(r^2)^2*r⁻¹+Real.sqrt r⁻¹
      ≤ 15*r^2*((r^3)⁻¹)^(1087/1300:ℝ) := by
  let L := r⁻¹
  have lp : 0<L := inv_pos.mpr rp
  have L1 : 1≤L := (one_le_inv₀ rp).mpr r1
  let Q := L^(661/1300:ℝ)
  have Qp : 0<Q := Real.rpow_pos_of_pos lp _
  have Q1 : 1≤Q := Real.one_le_rpow L1 (by norm_num)
  have four : 2+2*L≤4*L := by linarith
  have log4 : Real.log (2+2*L)≤64*L^(11/650:ℝ) := by
    have H := Real.log_le_log (by linarith : 0<2+2*L) four
    have J := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos lp (11/650:ℝ))
    rw [Real.log_rpow lp] at J
    have K := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    rw [Real.log_mul (by norm_num) lp.ne'] at H
    have lp4 : 1≤L^(11/650:ℝ) := Real.one_le_rpow L1 (by norm_num)
    linarith only [H,J,K,lp4]
  have Qsq : Q^2=L*L^(11/650:ℝ) := by
    dsimp only [Q]
    calc
      _ = L^(661/650:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul lp.le]; norm_num
      _ = L^(1:ℝ)*L^(11/650:ℝ) := by rw [←Real.rpow_add lp]; norm_num
      _ = _ := by rw [Real.rpow_one]
  have logpos : 0≤Real.log (2+2*L) := Real.log_nonneg (by linarith)
  have sqrt₁ : Real.sqrt (2*L*Real.log (2+2*L))≤12*Q := by
    have P := mul_le_mul_of_nonneg_left log4 (show 0≤2*L by positivity)
    have S := Real.sq_sqrt (mul_nonneg (by positivity : 0≤2*L) logpos)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [S,mul_pow,Qsq]
    nlinarith only [P,mul_nonneg lp.le (Real.rpow_nonneg lp.le (11/650:ℝ))]
  have sqrt₂ : Real.sqrt L≤Q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
  have rr : 2*(r^2)^2*L≤2*Q := by
    have H : 2*(r^2)^2*L=2*r^3 := by dsimp only [L]; field_simp [rp.ne']
    rw [H]
    exact mul_le_mul_of_nonneg_left ((pow_le_one₀ rp.le r1).trans Q1) (by norm_num)
  have phys : r^2*((r^3)⁻¹)^(1087/1300:ℝ)=Q := by
    have e : (r^3)⁻¹=L^3 := by dsimp only [L]; rw [inv_pow]
    have r2 : r^2=L^(-(2:ℝ)) := by
      calc
        _ = (L^2)⁻¹ := by simp [L]
        _ = _ := by rw [←Real.rpow_natCast L 2,←Real.rpow_neg lp.le]; norm_num
    rw [e,r2,←Real.rpow_natCast L 3,←Real.rpow_mul lp.le,←Real.rpow_add lp]
    norm_num [Q]
  rw [mul_assoc (15:ℝ),phys]
  change Real.sqrt (2*L*Real.log (2+2*L))+2*(r^2)^2*L+Real.sqrt L≤15*Q
  linarith only [sqrt₁,sqrt₂,rr]

theorem actual_polylog_whole_line_short_residual :
    ∃ C : ℝ,0≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (s r : ℝ),0<r → r≤1 → 0<s-4*r^4 →
      let h := 2*r^3
      let F := physicalKSGalileanHeight φ hφ 0 s
      (∀ t∈Icc (s-4*r^4) (s+h),∀ y,|physicalKSGalileanVelocity φ hφ 0 s t y|≤(r^3)⁻¹) →
      ∀ x,|F (s+h) x-polylogHopfLax (F s) h x|≤C*((r^3)⁻¹)^(1087/1300:ℝ) := by
  obtain ⟨C,c1,localStep⟩ := actual_polylog_physical_short_hopf_lax
  refine ⟨15*C,by positivity,?_⟩
  intro φ hφ s r rp r1 sp h F cap x
  have ps : 0<s := sp.trans_le (sub_le_self s (by positivity))
  have hs : s∈Icc (s-4*r^4) (s+h) :=
    ⟨sub_le_self _ (by positivity),le_add_of_nonneg_right (by dsimp only [h]; positivity)⟩
  have dh (x : ℝ) := hasDerivAt_physicalKSGalileanHeight_space φ hφ 0 s s x ps
  have lip (y z : ℝ) : |F s y-F s z|≤(r^3)⁻¹*|y-z| :=
    Convex.norm_image_sub_le_of_norm_deriv_le (s:=univ) (fun w _ => (dh w).differentiableAt)
      (fun w _ => by rw [(dh w).deriv,Real.norm_eq_abs]; exact cap s hs w)
      convex_univ (mem_univ _) (mem_univ _)
  have room : 2*h*(r^3)⁻¹≤11 := by
    dsimp only [h]
    rw [mul_assoc, mul_assoc (2:ℝ) (r^3), mul_inv_cancel₀ (pow_ne_zero _ rp.ne')]
    norm_num
  have Q := actual_polylog_whole_hopf_lax_eq_clipped (show 0<h by dsimp only [h]; positivity)
    (show 0≤(r^3)⁻¹ by positivity) (x:=x) room lip
  rw [Q]
  have H := localStep φ hφ s x r rp r1 sp (fun t ht y _ => cap t ht y)
  have D := mul_le_mul_of_nonneg_left (short_residual_powers r rp r1) (zero_le_one.trans c1)
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos rp)).mp
  calc
    _ ≤ C*(Real.sqrt (2*r⁻¹*Real.log (2+2*r⁻¹))+2*(r^2)^2*r⁻¹+Real.sqrt r⁻¹) := by
      simpa only [F,h,mul_comm] using H
    _ ≤ _ := D.trans_eq (by ring)

theorem actual_polylog_root_short_step :
    ∃ C : ℝ,0≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (M T : ℝ),8≤M →
      (∀ t∈Icc (1:ℝ) T,∀ x,|physicalKSHeightSlope φ hφ t x|≤M) →
      ∀ s,2≤s → s+2/M≤T → ∀ x,
      |physicalKSHeight φ hφ (s+2/M) x-
        polylogHopfLax (physicalKSHeight φ hφ s) (2/M) x|≤C*M^(1087/1300:ℝ) := by
  obtain ⟨C,c0,step⟩ := actual_polylog_whole_line_short_residual
  refine ⟨C,c0,?_⟩
  intro φ hφ M T M8 cap s s2 top x
  let r := M^(-(1/3:ℝ))
  have Mp : 0<M := by linarith
  have rp : 0<r := Real.rpow_pos_of_pos Mp _
  have cube : r^3=M⁻¹ := by
    dsimp only [r]
    rw [←Real.rpow_natCast,←Real.rpow_mul Mp.le]
    norm_num [Real.rpow_neg_one]
  have rhalf : r≤1/2 := by
    have H := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<8 by norm_num) M8
      (show -(1/3:ℝ)≤0 by norm_num)
    have E : (8:ℝ)^(-(1/3:ℝ))=1/2 := by
      rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      norm_num [Real.rpow_neg_one]
    exact H.trans_eq E
  have r4 : 4*r^4≤1/4 := by
    have H := pow_le_pow_left₀ rp.le rhalf 4
    norm_num at H
    linarith only [H]
  have floor : 1≤s-4*r^4 := by linarith only [s2,r4]
  have time : 2*r^3=2/M := by rw [cube,div_eq_mul_inv]
  have A := step φ hφ s r rp (rhalf.trans (by norm_num)) (zero_lt_one.trans_le floor)
    (fun t ht y => by
      simpa only [physicalKSGalileanVelocity,zero_mul,add_zero,sub_zero,cube,inv_inv] using
        cap t ⟨floor.trans ht.1,ht.2.trans (by simpa only [time] using top)⟩ y) x
  have gauge (t : ℝ) : physicalKSGalileanHeight φ hφ 0 s t=physicalKSHeight φ hφ t := by
    funext y
    simp [physicalKSGalileanHeight]
  simpa only [gauge,time,cube,inv_inv,div_eq_mul_inv] using A

/-- Dyadic path comparison before imposing the logarithmic time condition. -/
theorem polylog_path_clock_price (n : ℕ) (np : 0<n) (M T C D : ℝ)
    (mp : 0<M) (cp : 0≤C) (_dp : 0≤D) (dm : D≤C*M^(1087/1300:ℝ))
    (clock : (n:ℝ)≤2+M*T) :
    2*((Nat.log 2 n+1:ℕ):ℝ)*Real.sqrt (2*(4*D/(2/M)))≤
      4*(1+Real.log (2+M*T)/Real.log 2)*Real.sqrt C*M^(2387/2600:ℝ) := by
  have two : 0<Real.log 2 := Real.log_pos (by norm_num)
  have nn : (0:ℝ)<n := by exact_mod_cast np
  have power : (2:ℝ)^(Nat.log 2 n)≤n := by exact_mod_cast Nat.pow_log_le_self 2 np.ne'
  have logb := Real.log_le_log (by positivity : 0<(2:ℝ)^(Nat.log 2 n)) (power.trans clock)
  rw [Real.log_pow] at logb
  have scale : (Nat.log 2 n:ℝ)≤Real.log (2+M*T)/Real.log 2 := (le_div_iff₀ two).2 logb
  have sqM : (M^(2387/2600:ℝ))^2=M^(1087/1300:ℝ)*M := by
    rw [←Real.rpow_mul_natCast mp.le,←Real.rpow_add_one mp.ne']
    norm_num
  have sqC := Real.sq_sqrt cp
  have bound : Real.sqrt (2*(4*D/(2/M)))≤2*Real.sqrt C*M^(2387/2600:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · rw [show 2*(4*D/(2/M))=4*D*M by field_simp,mul_pow,mul_pow,sqC,sqM]
      nlinarith only [mul_le_mul_of_nonneg_right dm mp.le]
  have pos : 0≤1+Real.log (2+M*T)/Real.log 2 := by
    have H : 0≤(Nat.log 2 n:ℝ) := by positivity
    linarith
  rw [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ (2*(1+Real.log (2+M*T)/Real.log 2))*(2*Real.sqrt C*M^(2387/2600:ℝ)) :=
      mul_le_mul (by linarith) bound (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

theorem polylog_physical_path_clock (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s M T C D B : ℝ) (N : ℕ) (sp : 0<s) (mp : 0<M) (cp : 0≤C) (dp : 0≤D)
    (dm : D≤C*M^(1087/1300:ℝ)) (time : ((N+1:ℕ):ℝ)≤2+M*T) :
    let h := 2/M
    let t := fun i : ℕ => s+(i:ℝ)*h
    let H := fun i => physicalKSHeight φ hφ (t i)
    (∀ i<N+1,∀ x,|physicalKSHeightSlope φ hφ (t i) x|≤M) →
    (∀ x,|physicalKSHeightSlope φ hφ s x|≤B) →
    (∀ i<N+1,∀ y,|H (i+1) y-sInf (range (fun x => H i x+(y-x)^2/(2*h)))|≤D) →
    ∀ x y,|H (N+1) y-H (N+1) x|≤
      (B+4*(1+Real.log (2+M*T)/Real.log 2)*Real.sqrt C*M^(2387/2600:ℝ))*|y-x|+2*D := by
  intro h t H cap start err
  have hp : 0<h := by dsimp only [h]; positivity
  have pt (i : ℕ) : 0<t i := by dsimp only [t]; positivity
  have Der (i : ℕ) (x : ℝ) := (physicalKSHeight_derivative_laws φ hφ (pt i) x).1
  let R := fun i y => H (i+1) y-sInf (range (fun x => H i x+(y-x)^2/(2*h)))
  have eq (i : ℕ) (y : ℝ) : H (i+1) y=sInf (range (fun x => H i x+(y-x)^2/(2*h)))+R i y := by dsimp only [R]; ring
  have lip (i : ℕ) (hi : i<N+1) : LipschitzWith (⟨M,mp.le⟩ : ℝ≥0) (H i) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (Der i x).differentiableAt)
    intro x
    rw [(Der i x).deriv]
    exact_mod_cast (cap i hi x)
  have path := polylog_path_terminal_modulus H R N h M D B hp mp.le dp
    (fun i _ => continuous_iff_continuousAt.mpr fun x => (Der i x).continuousAt)
    (fun i hi x y => (lip i hi).dist_le_mul x y)
    (fun x => ⟨_,Der 0 x,by simpa only [t,Nat.cast_zero,zero_mul,add_zero] using start x⟩)
    (fun i _ => eq i) err
  have fee := polylog_path_clock_price (N+1) (Nat.succ_pos _) M T C D mp cp dp dm time
  intro x y
  exact (path.2 x y).trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl fee) (abs_nonneg _)) le_rfl)

/-- The identity 1/13 + 2387/2600 = 199/200 leaves a gain of 1/200.
This gain exceeds the 1/300 needed by the mass-to-point argument. -/
theorem polylog_unit_height_oscillation (C B L : ℝ) (cp : 0≤C) (bp : 0≤B) (lp : 0≤L) :
    ∃ K : ℝ,0≤K ∧ ∀ (M T D : ℝ),1≤M → D≤C*M^(1087/1300:ℝ) →
    Real.log (2+M*T)≤M^(1/13:ℝ) →
    ∀ H : ℝ→ℝ,(∀ x y,|H y-H x|≤(B+4*(1+Real.log (2+M*T)/Real.log 2)*Real.sqrt C*M^(2387/2600:ℝ))*|y-x|+2*D) →
    ∀ x y,|y-x|≤L → |H y/M-H x/M|≤K*M^(-(1/200:ℝ)) := by
  let c := 4*(1+1/Real.log 2)*Real.sqrt C
  have lg : 0<Real.log 2 := Real.log_pos (by norm_num)
  have cq : 0≤c := by dsimp [c]; positivity
  let K := (B+c)*L+2*C
  refine ⟨K,by dsimp only [K]; positivity,?_⟩
  intro M T D big dmax logcap H mod x y close
  have mp : 0<M := zero_lt_one.trans_le big
  have q1 : 1≤M^(1/13:ℝ) := Real.one_le_rpow big (by norm_num)
  have q2 : 1≤M^(199/200:ℝ) := Real.one_le_rpow big (by norm_num)
  have q3 : M^(1087/1300:ℝ)≤M^(199/200:ℝ) := Real.rpow_le_rpow_of_exponent_le big (by norm_num)
  have sum : M^(1/13:ℝ)*M^(2387/2600:ℝ)=M^(199/200:ℝ) := by rw [←Real.rpow_add mp]; norm_num
  have Lg : 1+Real.log (2+M*T)/Real.log 2≤(1+1/Real.log 2)*M^(1/13:ℝ) := by
    have H := div_le_div_of_nonneg_right logcap lg.le
    rw [show (1+1/Real.log 2)*M^(1/13:ℝ)=M^(1/13:ℝ)+M^(1/13:ℝ)/Real.log 2 by ring]
    linarith
  have gain : 4*(1+Real.log (2+M*T)/Real.log 2)*Real.sqrt C*M^(2387/2600:ℝ)≤c*M^(199/200:ℝ) := by
    rw [←sum]; dsimp only [c]
    nlinarith only [mul_le_mul_of_nonneg_right Lg (mul_nonneg (Real.sqrt_nonneg C) (Real.rpow_nonneg mp.le (2387/2600:ℝ)))]
  have price := mul_le_mul (add_le_add (show B≤B*M^(199/200:ℝ) by nlinarith only [mul_le_mul_of_nonneg_left q2 bp]) gain) close
    (abs_nonneg _) (by positivity)
  have r := mod x y
  have budget : |H y-H x|≤K*M^(199/200:ℝ) := by
    dsimp only [K]
    nlinarith only [r,price,dmax,mul_le_mul_of_nonneg_left q3 cp]
  rw [←sub_div,abs_div,abs_of_pos mp,div_le_iff₀ mp]
  have pay : M^(-(1/200:ℝ))*M=M^(199/200:ℝ) := by rw [←Real.rpow_add_one mp.ne']; norm_num
  simpa only [mul_assoc,pay] using budget

theorem polylog_physical_height_oscillation (C B L : ℝ) (cp : 0≤C) (bp : 0≤B) (lp : 0≤L) :
    ∃ K : ℝ,0≤K ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (M T : ℝ),1≤M →
    Real.log (2+M*T)≤M^(1/13:ℝ) →
    let h := 2/M
    let H := physicalKSHeight φ hφ
    (∀ s∈Icc 2 T,∀ x,|physicalKSHeightSlope φ hφ s x|≤M) →
    (∀ s∈Icc (2:ℝ) 4,∀ x,|physicalKSHeightSlope φ hφ s x|≤B) →
    (∀ s∈Icc 2 (T-h),∀ y,|H (s+h) y-sInf (range (fun x => H s x+(y-x)^2/(2*h)))|≤C*M^(1087/1300:ℝ)) →
    ∀ t∈Icc (2:ℝ) T,∀ x y,|y-x|≤L → |H t y/M-H t x/M|≤K*M^(-(1/200:ℝ)) := by
  obtain ⟨K,kp,rule⟩ := polylog_unit_height_oscillation C B L cp bp lp
  refine ⟨max K (B*L),kp.trans (le_max_left ..),?_⟩
  intro φ hφ M T big logcap h H cap start err t ht x y close
  have mp := zero_lt_one.trans_le big
  have hp : 0<h := by dsimp only [h]; positivity
  have h2 : h≤2 := (div_le_iff₀ mp).mpr (by linarith)
  have fac : 0≤M^(-(1/200:ℝ)) := Real.rpow_nonneg mp.le _
  rcases le_or_gt (2+h) t with late|early
  · obtain ⟨s,N,slow,sfast,last,clock,allTimes⟩ := polylog_path_time_grid M t T mp late ht.2
    have inM (i : ℕ) (hi : i<N+1) : s+(i:ℝ)*h∈Icc 2 T := ⟨(allTimes i hi.le).1,(allTimes i hi.le).2.trans ht.2⟩
    have grid := polylog_physical_path_clock φ hφ s M T C (C*M^(1087/1300:ℝ)) B N (by linarith) mp cp (by positivity) le_rfl clock
      (fun i hi x => cap _ (inM i hi) x) (start s ⟨slow,by linarith⟩)
      (fun i hi y => by
        have next := (allTimes (i+1) (by omega)).2.trans ht.2
        have order : s+(i:ℝ)*h≤T-h := by push_cast at next; linarith only [next]
        have e := err _ ⟨(inM i hi).1,order⟩ y
        simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using e)
    have price := rule M T _ big le_rfl logcap (H t) (by
      intro u v
      simpa only [H,last,h] using grid u v) x y close
    exact price.trans (mul_le_mul_of_nonneg_right (le_max_left ..) fac)
  · let Der := fun z => (physicalKSHeight_derivative_laws φ hφ (show 0<t by linarith only [ht.1]) z).1
    have lc : LipschitzWith (⟨B,bp⟩ : ℝ≥0) (H t) := by
      apply lipschitzWith_of_nnnorm_deriv_le (fun z => (Der z).differentiableAt)
      intro z; rw [(Der z).deriv]; exact_mod_cast (start t ⟨ht.1,by linarith⟩ z)
    have Lc : |H t y-H t x|≤B*|y-x| := lc.dist_le_mul y x
    have pow : M⁻¹≤M^(-(1/200:ℝ)) := by
      rw [←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le big (by norm_num)
    rw [←sub_div,abs_div,abs_of_pos mp,div_eq_mul_inv]
    exact (mul_le_mul (Lc.trans (mul_le_mul_of_nonneg_left close bp)) pow (inv_nonneg.mpr mp.le) (mul_nonneg bp lp)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) fac)

end KS.Stability.VelocityBounds
