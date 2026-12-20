import KS.Stability.SeparatedScales.ForwardPhaseKernelNorm
open Complex Set MeasureTheory
namespace KS.Stability.ForwardPhase

theorem row_weight (ζ:ℂ) {u:Mode} {d:ℕ} (vu:valid d u) (h:ℕ):
    let f:=fun x:ℝ=>(x:ℂ)^h*rowFun ζ x*ex u x
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),f x)=LL ζ u h:=by
  intro f;let F:=fun (i:Mode) (x:ℝ)=>(x:ℂ)^h*rowMode ζ i x*ex u x
  have E:f=fun x=>total modes (fun i=>F i x):=by
    funext x;dsimp only [f,rowFun];rw [mul_total,total_mul]
  have H (i:Mode) (hi:i∈modes):IntegrableOn (F i) (Ioi 0) volume ∧
      (∫ x in Ioi (0:ℝ),F i x)=lin (yy ζ) (tt ζ) mm i u h:=row_moment ζ (mode_valid hi) vu h
  rw [E];obtain ⟨I,Q⟩:=int_total modes F (μ:=volume.restrict (Ioi 0)) (fun i hi=>(H i hi).1)
  exact ⟨I,Q.trans (total_congr_on _ _ _ (fun i hi=>(H i hi).2))⟩

private theorem affine_pair {u:Mode} {d:ℕ} (vu:valid d u) (a b c e:ℂ):
    let f:=fun x:ℝ=>(a+b*x)*(c+e*x)*ex u x
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),f x)=
       a*(c*mm u 0+e*mm u 1)+b*(c*mm u 1+e*mm u 2):=by
  intro f;let F:=fun (j:ℕ) (x:ℝ)=>(x:ℂ)^j*ex u x
  have R (j:ℕ): IntegrableOn (F j) (Ioi 0) volume ∧ (∫ x in Ioi (0:ℝ),F j x)=mm u j:=raw_moment vu j
  have E:f=fun x=>(a*c)*F 0 x+(a*e+b*c)*F 1 x+(b*e)*F 2 x:=by funext x;dsimp only [f,F];ring
  have I:IntegrableOn (fun x=>(a*c)*F 0 x+(a*e+b*c)*F 1 x) (Ioi 0) volume:=
    ((R 0).1.const_mul _).add ((R 1).1.const_mul _)
  rw [E];refine ⟨I.add ((R 2).1.const_mul _),?_⟩
  rw [integral_add I ((R 2).1.const_mul _),integral_add ((R 0).1.const_mul _) ((R 1).1.const_mul _)]
  simp only [integral_const_mul,(R 0).2,(R 1).2,(R 2).2];ring

private theorem section_product (ζ:ℂ) {j k:Mode} (jv:valid 6 j) (kv:valid 6 k) (y:ℝ):
    let u:=plusIdx j k
    let r:=fun s:ℝ=>rowFun ζ s*rowMode ζ j (s+y)*(rowMode ζ k y*ex k s)
    let m0:=yy ζ j*LL ζ u 1+tt ζ j*LL ζ u 0
    let m1:=yy ζ j*LL ζ u 0
    IntegrableOn r (Ioi 0) ∧ (∫ s in Ioi (0:ℝ),r s)=(m0+m1*y)*(tt ζ k+yy ζ k*y)*ex u y:=by
  intro u r m0 m1
  let F:=fun (h:ℕ) (s:ℝ)=>(s:ℂ)^h*rowFun ζ s*ex u s
  have R (h:ℕ):IntegrableOn (F h) (Ioi 0) volume ∧ (∫ s in Ioi (0:ℝ),F h s)=LL ζ u h:=row_weight ζ (plus_valid jv kv) h
  let Z:=(tt ζ k+yy ζ k*y)*ex u y
  let A:=(tt ζ j+yy ζ j*y)*Z
  let B:=yy ζ j*Z
  have E:r=fun s=>A*F 0 s+B*F 1 s:=by
    funext s
    have eq:ex j (s+y)=ex j s*ex j y:=by unfold ex;push_cast;rw [mul_add,Complex.exp_add]
    dsimp only [r,F,A,B,Z,rowMode,u];rw [eq,←ex_product jv kv,←ex_product jv kv];push_cast;ring
  rw [E];refine ⟨((R 0).1.const_mul A).add ((R 1).1.const_mul B),?_⟩
  rw [integral_add ((R 0).1.const_mul A) ((R 1).1.const_mul B),integral_const_mul,integral_const_mul,(R 0).2,(R 1).2]
  dsimp only [A,B,m0,m1,Z];ring

theorem triangular_inner_integral (ζ:ℂ):
    2*(∫ y in Ioi (0:ℝ),∫ s in Ioi (0:ℝ),rowFun ζ s*rowFun ζ (s+y)*triangular ζ s y)=inner6 ζ:=by
  let F:=fun (j k:Mode) (s y:ℝ)=>rowFun ζ s*rowMode ζ j (s+y)*(rowMode ζ k y*ex k s)
  let G:=fun (j k:Mode) (y:ℝ)=>
    let u:=plusIdx j k
    ((yy ζ j*LL ζ u 1+tt ζ j*LL ζ u 0)+(yy ζ j*LL ζ u 0)*y)*(tt ζ k+yy ζ k*y)*ex u y
  have J (y:ℝ):(∫ s in Ioi (0:ℝ),rowFun ζ s*rowFun ζ (s+y)*triangular ζ s y)=
      total modes (fun j=>total modes (fun k=>G j k y)):=by
    have E (s:ℝ):rowFun ζ s*rowFun ζ (s+y)*triangular ζ s y=total modes (fun j=>total modes (fun k=>F j k s y)):=by
      change rowFun ζ s*total modes (fun j=>rowMode ζ j (s+y))*total modes (fun k=>rowMode ζ k y*ex k s)=_
      rw [mul_total modes (rowFun ζ s) (fun j=>rowMode ζ j (s+y)),total_mul];apply total_congr_on;intro j hj;exact mul_total _ _ _
    simp_rw [E];exact (int_grid (fun j k s=>F j k s y) _ (fun j hj k hk=>section_product ζ (mode_valid hj) (mode_valid hk) y)).2
  simp_rw [J]
  exact congrArg (2*·) (int_grid G _ (fun j hj k hk=>affine_pair (plus_valid (mode_valid hj) (mode_valid hk))
    (yy ζ j*LL ζ (plusIdx j k) 1+tt ζ j*LL ζ (plusIdx j k) 0) (yy ζ j*LL ζ (plusIdx j k) 0)
    (tt ζ k) (yy ζ k))).2
end KS.Stability.ForwardPhase