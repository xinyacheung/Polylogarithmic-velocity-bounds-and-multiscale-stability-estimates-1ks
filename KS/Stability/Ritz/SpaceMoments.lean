import KS.Stability.Ritz.FiniteTailMode

open Set MeasureTheory Complex
namespace KS.Stability.RitzGram

noncomputable def decay (d x:ℝ):=Real.exp (-d*x)
noncomputable def factor (d:ℝ) (j:ℕ):ℝ:=(j.factorial:ℝ)/d^(j+1)

theorem shifted_real (L:ℝ) {d:ℝ} (dp:0<d) (j:ℕ) :
    let f:=fun x:ℝ=>(x-L)^j*decay d x
    IntegrableOn f (Ioi L) ∧ (∫ x in Ioi L,f x)=decay d L*factor d j := by
  intro f
  let z:ℂ:=d
  have E (x:ℝ):(((x-L:ℝ):ℂ)^j*Complex.exp (-z*x))=(f x:ℂ):=by
    simp only [f,decay,z,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_exp,Complex.ofReal_neg]
  have H:=ritz_shifted_integrable (show 0<z.re from dp) L j
  change IntegrableOn (fun x:ℝ=>((x-L:ℝ):ℂ)^j*Complex.exp (-z*x)) (Ioi L) volume at H
  simp_rw [E] at H
  have I:IntegrableOn f (Ioi L) volume:=by exact H.re
  have K:=ritz_shifted_moment (show 0<z.re from dp) L j
  simp_rw [E] at K
  have castIntegral : (∫ x in Ioi L,(f x:ℂ))=Complex.ofReal (∫ x in Ioi L,f x):=integral_complex_ofReal (μ:=volume.restrict (Ioi L)) (f:=f)
  rw [castIntegral] at K
  refine ⟨I,?_⟩
  apply Complex.ofReal_injective
  refine K.trans ?_
  simp only [decay,factor,z,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_natCast]
  ring

noncomputable def shiftedPoly (d:ℝ) (j:ℕ) : ℝ :=
  match j with
  | 0=>factor d 0
  | 1=>32*factor d 0+factor d 1
  | 2=>32^2*factor d 0+64*factor d 1+factor d 2
  | _=>32^3*factor d 0+(3*32^2)*factor d 1+96*factor d 2+factor d 3

theorem finite_edge_moment {d:ℝ} (dp:0<d) (j:Fin 4) :
    let f:=fun x:ℝ=>x^j.val*decay d x
    IntegrableOn f (Ioi 32) ∧ (∫ x in Ioi (32:ℝ),f x)=decay d 32*shiftedPoly d j.val := by
  let g:=fun (i:ℕ) (x:ℝ)=>(x-32)^i*decay d x
  have H (i:ℕ):IntegrableOn (g i) (Ioi 32) volume ∧ (∫ x in Ioi (32:ℝ),g i x)=decay d 32*factor d i:=shifted_real 32 dp i
  have S (a b c e:ℝ) :
      let f:=fun x:ℝ=>a*g 0 x+b*g 1 x+c*g 2 x+e*g 3 x
      IntegrableOn f (Ioi 32) ∧ (∫ x in Ioi (32:ℝ),f x)=decay d 32*(a*factor d 0+b*factor d 1+c*factor d 2+e*factor d 3):=by
    intro f
    have I0:IntegrableOn (fun x=>a*g 0 x) (Ioi 32) volume:=(H 0).1.const_mul _
    have I1:IntegrableOn (fun x=>b*g 1 x) (Ioi 32) volume:=(H 1).1.const_mul _
    have I2:IntegrableOn (fun x=>c*g 2 x) (Ioi 32) volume:=(H 2).1.const_mul _
    have I3:IntegrableOn (fun x=>e*g 3 x) (Ioi 32) volume:=(H 3).1.const_mul _
    have I01:IntegrableOn (fun x=>a*g 0 x+b*g 1 x) (Ioi 32) volume:=I0.add I1
    have I012:IntegrableOn (fun x=>a*g 0 x+b*g 1 x+c*g 2 x) (Ioi 32) volume:=I01.add I2
    refine ⟨I012.add I3,?_⟩
    dsimp only [f];rw [integral_add I012 I3,integral_add I01 I2,integral_add I0 I1]
    simp_rw [integral_const_mul,(H _).2];ring
  intro f
  let a:ℝ:=32^j.val
  let b:ℝ:=![0,1,64,3*32^2] j
  let c:ℝ:=![0,0,1,96] j
  let e:ℝ:=![0,0,0,1] j
  have E:f=fun x=>a*g 0 x+b*g 1 x+c*g 2 x+e*g 3 x:=by
    funext x;fin_cases j <;> dsimp [f,g,a,b,c,e] <;> ring
  rw [E]
  refine ⟨(S a b c e).1,(S a b c e).2.trans ?_⟩
  congr 1
  fin_cases j
  · change 32^0*factor d 0+0*factor d 1+0*factor d 2+0*factor d 3=factor d 0
    ring
  · change 32^1*factor d 0+1*factor d 1+0*factor d 2+0*factor d 3=32*factor d 0+factor d 1
    ring
  · change 32^2*factor d 0+64*factor d 1+1*factor d 2+0*factor d 3=32^2*factor d 0+64*factor d 1+factor d 2
    ring
  · change 32^3*factor d 0+3*32^2*factor d 1+96*factor d 2+1*factor d 3=32^3*factor d 0+3*32^2*factor d 1+96*factor d 2+factor d 3
    ring

theorem edge_decay :
    decay (49/100) 32≤1/5000000 ∧ decay (98/100) 32≤(1/5000000)^2 ∧ decay (196/100) 32≤(1/5000000)^4 := by
  have x:decay (49/100) 32≤1/5000000:=by
    change Real.exp (-(49/100)*32)≤_
    rw [show -(49/100:ℝ)*32= -(15+(68/100:ℝ)) by norm_num,Real.exp_neg,Real.exp_add]
    rw [one_div]
    apply (inv_le_inv₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (by norm_num : (0:ℝ)<5000000)).mpr
    have p: (271/100:ℝ)≤Real.exp 1:=by
      apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1) 6)
      norm_num [Finset.sum_range_succ,Nat.factorial]
    have E:Real.exp (15:ℝ)=Real.exp 1^15:=by rw [←Real.exp_nat_mul];norm_num
    have q:=Real.add_one_le_exp (68/100)
    rw [E]
    calc (5000000:ℝ)≤(271/100)^15*(68/100+1):=by norm_num
         _≤_:=mul_le_mul (pow_le_pow_left₀ (by norm_num) p 15) q (by norm_num) (by positivity)
  have E (k:ℕ):decay (k*(49/100)) 32=decay (49/100) 32^k:=by dsimp only [decay];rw [←Real.exp_nat_mul];congr 1;ring
  refine ⟨x,?_,?_⟩
  · rw [show (98/100:ℝ)=(2:ℕ)*(49/100) by norm_num,E]
    exact pow_le_pow_left₀ (Real.exp_pos _).le x _
  · rw [show (196/100:ℝ)=(4:ℕ)*(49/100) by norm_num,E]
    exact pow_le_pow_left₀ (Real.exp_pos _).le x _
end KS.Stability.RitzGram
