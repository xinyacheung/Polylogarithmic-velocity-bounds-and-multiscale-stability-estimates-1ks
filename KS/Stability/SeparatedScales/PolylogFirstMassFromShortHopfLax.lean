import KS.Stability.SeparatedScales.PolylogPhysicalFirstTerminalMass
import KS.Stability.SeparatedScales.PolylogWholeLineShortResidual
import KS.Stability.FiniteIntervals.HLPhysicalRectangleMass
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- On the unit physical receiving box, the true local height comparison
already pays the first rectangle mass. The terminal estimate uses the
same real physical cylinder and its positive past. -/
theorem actual_polylog_first_half_mass_from_short_hopf_lax :
    ∃ C : ℝ,0<C ∧ ∀ (φ : H1) (realφ : star (h1ToL2 φ)=h1ToL2 φ)
      (s x r A : ℝ),0<r → r≤1/2 → 0<s-4*r^4 → 0≤A →
      let h := 2*r^3
      let F := physicalKSGalileanHeight φ realφ 0 s
      let V := physicalKSGalileanVelocity φ realφ 0 s
      (∀ t∈Icc (s-4*r^4) (s+h),∀ y,|V t y|≤(r^3)⁻¹) →
      (∀ y∈Icc (x-10) (x+10),∀ z∈Icc (x-10) (x+10),
        r^3*|F s y-F s z|≤A*r^(3/32:ℝ)) →
      r^6*(∫ y in x-1/2..x+1/2,(V (s+h) y)^2)≤C*(1+A)*r^(3/32:ℝ) := by
  obtain ⟨C,c1,step⟩ := actual_polylog_whole_line_short_residual
  obtain ⟨D,J,d1,j1,energy⟩ := actual_polylog_physical_first_terminal_mass
  let K := 16*(6*(1+C)+2*(rayKernelCost 3+rayKernelCost 1))+3*J^2
  have cost (j : ℕ) : 0≤rayKernelCost j :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => abs_nonneg _)
  have Kp : 0<K := by
    have H3 := cost 3
    have H1 := cost 1
    dsimp only [K]
    positivity
  refine ⟨192*D*K,by positivity,?_⟩
  intro φ realφ s x r A rp rhalf sp Ap h F V cap osc
  let L := r⁻¹
  have Lp : 0<L := inv_pos.mpr rp
  have r1 : r≤1 := rhalf.trans (by norm_num)
  have L1 : 1≤L := (one_le_inv₀ rp).mpr r1
  have hs : 0<s := sp.trans_le (sub_le_self _ (by positivity))
  have rl : r*L=1 := mul_inv_cancel₀ rp.ne'
  have rtime : r^4*L=r^3 := by dsimp only [L]; field_simp [rp.ne']
  have pos (d : ℝ) : 0<L^d := Real.rpow_pos_of_pos Lp _
  have comb (a b : ℝ) : L^a*L^b=L^(a+b) := (Real.rpow_add Lp a b).symm
  have invL (d : ℝ) : L^d=r^(-d) := by
    dsimp only [L]
    rw [Real.inv_rpow rp.le,Real.rpow_neg rp.le]
  let B := (1+C+A)*L^(6/25-3/32:ℝ)
  have Bp : 0≤B := by dsimp only [B]; positivity
  have base : B*L^(19/25:ℝ)=(1+C+A)*L*r^(3/32:ℝ) := by
    dsimp only [B]
    rw [mul_assoc,comb,show (6/25-3/32:ℝ)+19/25=1-(3/32:ℝ) by norm_num,
      Real.rpow_sub Lp,Real.rpow_one,div_eq_mul_inv,invL,Real.rpow_neg rp.le,inv_inv]
    ring
  have side (y : ℝ) : x+r*(L*y)=x+y := by rw [←mul_assoc,rl,one_mul]
  have bc : (r^2)^2≤L^(-(6/25:ℝ)) := by
    rw [invL,neg_neg,←pow_mul,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge rp r1 (by norm_num)
  have lip (y z : ℝ) : |F s y-F s z|≤(r^3)⁻¹*|y-z| := by
    have dh (x : ℝ) := hasDerivAt_physicalKSGalileanHeight_space φ realφ 0 s s x hs
    exact Convex.norm_image_sub_le_of_norm_deriv_le (s:=univ) (fun w _ => (dh w).differentiableAt)
      (fun w _ => by
        rw [(dh w).deriv,Real.norm_eq_abs]
        exact cap s ⟨sub_le_self _ (by positivity),le_add_of_nonneg_right (by dsimp only [h]; positivity)⟩ w)
      convex_univ (mem_univ _) (mem_univ _)
  have hp : 0<h := by dsimp only [h]; positivity
  have four : 2*h*(r^3)⁻¹=4 := by dsimp only [h]; field_simp [rp.ne']; norm_num
  have res (y : ℝ) (hy : y∈Icc (x-6) (x+6)) :
      r^2*(finiteProtectedHLValue (F s) (x-11) (x+11) h y-F (s+h) y)
        ≤B*(Real.sqrt (2*L*Real.log (2+2*L))+2*(r^2)^2*L) := by
    have Q := actual_polylog_whole_hopf_lax_eq_clipped hp
      (show 0≤(r^3)⁻¹ by positivity) (x:=y) (R:=4) four.le lip
    have y4 : y∈Icc (y-4) (y+4) := ⟨by linarith,by linarith⟩
    have y11 : y∈Icc (x-11) (x+11) := ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    obtain ⟨z,hz,_,he,_⟩ := finiteProtectedHLValue_attained hp
      (show 0≤(r^3)⁻¹ by positivity) y4 (fun v _ w _ => lip v w)
    obtain ⟨_,_,Dmin,Deq,_⟩ := finiteProtectedHLValue_attained hp
      (show 0≤(r^3)⁻¹ by positivity) y11 (fun v _ w _ => lip v w)
    have cut : finiteProtectedHLValue (F s) (x-11) (x+11) h y≤polylogHopfLax (F s) h y := by
      rw [Q,he,Deq]
      exact Dmin z ⟨by linarith only [hz.1,hy.1],by linarith only [hz.2,hy.2]⟩
    have H := step φ realφ s r rp r1 sp cap y
    have lower : polylogHopfLax (F s) h y-F (s+h) y≤C*((r^3)⁻¹)^(7/8:ℝ) := by
      rw [←neg_sub]
      exact (neg_le_abs _).trans H
    have raw := (sub_le_sub_right cut (F (s+h) y)).trans lower
    have scale : r^2*((r^3)⁻¹)^(7/8:ℝ)=L^(5/8:ℝ) := by
      rw [←inv_pow,←Real.rpow_natCast_mul Lp.le,show r^2=L^(-2:ℝ) by
        rw [invL,neg_neg]; norm_num [Real.rpow_natCast],comb]
      norm_num
    have inv : (2+2*L)⁻¹≤(1/2:ℝ) :=
      (inv_le_comm₀ (by positivity) (by norm_num : (0:ℝ)<1/2)).mpr (by norm_num; linarith)
    have lg := Real.one_sub_inv_le_log_of_pos (show 0<2+2*L by positivity)
    have sh : L^(1/2:ℝ)≤Real.sqrt (2*L*Real.log (2+2*L)) := by
      rw [←Real.sqrt_eq_rpow]
      apply Real.sqrt_le_sqrt
      have O : 1/2≤Real.log (2+2*L) := by linarith only [lg,inv]
      nlinarith only [mul_le_mul_of_nonneg_left O Lp.le]
    calc
      _ ≤ C*L^(5/8:ℝ) := by
        have S := mul_le_mul_of_nonneg_left raw (sq_nonneg r)
        rwa [mul_left_comm (r^2) C,scale] at S
      _ ≤ B*L^(1/2:ℝ) := by
        dsimp only [B]
        rw [mul_assoc,comb]
        exact mul_le_mul (by linarith)
          (Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)) (pos _).le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sh.trans (le_add_of_nonneg_right (by positivity))) Bp
  have rect := finite_HL_physical_rectangle_mass φ realφ 0 s x r L (-11) 11 0 B hs rp L1
    (by norm_num) (by norm_num) (by rw [abs_zero]; positivity) Bp (pow_le_one₀ rp.le r1) bc
  simp only [side,rtime,zero_add,zero_mul,sub_zero,rl,←sub_eq_add_neg] at rect
  have mass := rect
    (fun t ht y _ => cap t ⟨(sub_le_self _ (mul_nonneg (by norm_num) (pow_nonneg rp.le 4))).trans ht.1,ht.2⟩ y)
    (fun y hy z hz => by
      rw [base]
      have S := mul_le_mul_of_nonneg_right (osc y hy z hz) Lp.le
      have E : r^3*L=r^2 := by dsimp only [L]; field_simp [rp.ne']
      rw [mul_comm (r^3) _,mul_assoc,E,mul_comm _ (r^2)] at S
      calc
        _ ≤ A*r^(3/32:ℝ)*L := S
        _ = A*(L*r^(3/32:ℝ)) := by ring
        _ ≤ (1+C+A)*(L*r^(3/32:ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring)
    res
  let I := ∫ t in (0:ℝ)..2,∫ y in (-1:ℝ)..1,(r^3*V (s+r^3*t) (x+y))^2
  let G := fun t : ℝ => ∫ y in x-1..x+1,(V t y)^2
  have space (t : ℝ) : (∫ y in (-1:ℝ)..1,(r^3*V (s+r^3*t) (x+y))^2)
      =r^6*G (s+r^3*t) := by
    simp only [mul_pow,←pow_mul,show 3*2=6 by norm_num,intervalIntegral.integral_const_mul]
    have sub := intervalIntegral.integral_comp_add_mul (fun y => (V (s+r^3*t) y)^2)
      (a:=(-1:ℝ)) (b:=1) (by norm_num : (1:ℝ)≠0) x
    simp only [one_mul,one_smul,inv_one,←sub_eq_add_neg] at sub
    rw [sub]
  have changeT : I=r^3*(∫ t in s..s+h,G t) := by
    dsimp only [I]
    simp only [space,intervalIntegral.integral_const_mul]
    have S := intervalIntegral.integral_comp_add_mul G (a:=(0:ℝ)) (b:=2)
      (pow_ne_zero 3 rp.ne') s
    simp only [mul_zero,add_zero,smul_eq_mul] at S
    rw [S,show r^3*2=h by dsimp only [h]; ring]
    field_simp [rp.ne']
  have pc : B*L^(-(6/25:ℝ))=(1+C+A)*r^(3/32:ℝ) := by
    dsimp only [B]
    rw [mul_assoc,comb,invL]
    norm_num
  have mass' : I≤K*(1+A)*r^(3/32:ℝ) := by
    rw [changeT]
    have S := mul_le_mul_of_nonneg_left mass (pow_nonneg rp.le 3)
    have cancel : r^3*(L^2/r)=1 := by dsimp only [L]; field_simp [rp.ne']
    rw [←mul_assoc,cancel,one_mul] at S
    rw [show 16*(6*B+2*(rayKernelCost 3+rayKernelCost 1))*L^(-(6/25:ℝ))=
      96*(B*L^(-(6/25:ℝ)))+32*(rayKernelCost 3+rayKernelCost 1)*L^(-(6/25:ℝ)) by ring,pc] at S
    have powbound : L^(-(6/25:ℝ))≤r^(3/32:ℝ) := by
      rw [invL,neg_neg]
      exact Real.rpow_le_rpow_of_exponent_ge rp r1 (by norm_num)
    have KK : 0≤rayKernelCost 3+rayKernelCost 1 := add_nonneg (cost 3) (cost 1)
    have absorb := mul_le_mul_of_nonneg_left powbound (show 0≤16*(2*(rayKernelCost 3+rayKernelCost 1)) by positivity)
    have amp := mul_le_mul_of_nonneg_right
      (show 1+C+A≤(1+C)*(1+A) by nlinarith only [mul_nonneg c1 Ap])
      (show 0≤96*r^(3/32:ℝ) by positivity)
    change r^3*(∫ t in s..s+h,G t)≤_
    dsimp only [K]
    nlinarith only [S,absorb,amp,mul_nonneg (show 0≤32*(rayKernelCost 3+rayKernelCost 1)*A by positivity)
      (Real.rpow_nonneg rp.le (3/32:ℝ)),mul_nonneg (show 0≤3*J^2*(1+A) by positivity)
      (Real.rpow_nonneg rp.le (3/32:ℝ))]
  have endpoint : 3*J^2*r≤K*(1+A)*r^(3/32:ℝ) := by
    have T : r≤r^(3/32:ℝ) := by
      nth_rw 1 [←Real.rpow_one r]
      exact Real.rpow_le_rpow_of_exponent_ge rp r1 (by norm_num)
    have T' := mul_le_mul_of_nonneg_left T (show 0≤3*J^2 by positivity)
    have P : 3*J^2≤K*(1+A) := by
      have P' : 3*J^2≤K := by
        dsimp only [K]
        exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
          (add_nonneg (by positivity) (mul_nonneg (by norm_num) (add_nonneg (cost 3) (cost 1)))))
      exact P'.trans (le_mul_of_one_le_right Kp.le (by linarith))
    exact T'.trans (mul_le_mul_of_nonneg_right P (Real.rpow_nonneg rp.le _))
  have result := energy φ realφ s x r (K*(1+A)*r^(3/32:ℝ)) rp r1 sp
    (fun t ht y _ => cap t ht y) endpoint mass'
  simpa only [mul_assoc] using result

end KS.Stability
