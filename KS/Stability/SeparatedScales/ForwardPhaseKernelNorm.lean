import KS.Stability.SeparatedScales.ForwardPhaseIntegrals
open Complex Set MeasureTheory
namespace KS.Stability.ForwardPhase

theorem int_grid (F:Mode→Mode→ℝ→ℂ) (c:Mode→Mode→ℂ)
    (I:∀ i∈modes,∀ j∈modes,IntegrableOn (F i j) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),F i j x)=c i j):
    let f:=fun x=>total modes (fun i=>total modes (fun j=>F i j x))
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),f x)=total modes (fun i=>total modes (c i)):=by
  intro f
  have P (i:Mode) (hi:i∈modes):
      IntegrableOn (fun x=>total modes (fun j=>F i j x)) (Ioi 0) volume ∧
      (∫ x in Ioi (0:ℝ),total modes (fun j=>F i j x))=total modes (c i):=by
    obtain ⟨J,E⟩:=int_total modes (F i) (μ:=volume.restrict (Ioi 0)) (fun j hj=>(I i hi j hj).1)
    exact ⟨J,E.trans (total_congr_on _ _ _ (fun j hj=>(I i hi j hj).2))⟩
  obtain ⟨J,E⟩:=int_total modes (fun i x=>total modes (fun j=>F i j x)) (μ:=volume.restrict (Ioi 0)) (fun i hi=>(P i hi).1)
  exact ⟨J,E.trans (total_congr_on _ _ _ (fun i hi=>(P i hi).2))⟩

theorem row_sqr_integral (ζ:ℂ):
    IntegrableOn (fun x=>rowFun ζ x^2) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),rowFun ζ x^2)=row6 ζ:=by
  let F:=fun i j x=>rowMode ζ i x*rowMode ζ j x
  have E:(fun x=>rowFun ζ x^2)=fun x=>total modes (fun i=>total modes (fun j=>F i j x)):=by
    funext x;rw [pow_two,rowFun,total_mul];apply total_congr_on;intro i hi
    exact mul_total _ _ _
  rw [E];exact int_grid F _ (fun i hi j hj=>pair_integral ζ (mode_valid hi) (mode_valid hj))

theorem scalar_integral (ζ:ℂ):
    IntegrableOn (fun x:ℝ=>sixV ζ x*(x:ℂ)^2) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),sixV ζ x*(x:ℂ)^2)=c6 ζ:=by
  let F:=fun i (x:ℝ)=>a ζ i.1 i.2*((x:ℂ)^2*ex i x)
  have one (i:Mode) (hi:i∈modes):IntegrableOn (F i) (Ioi 0) volume ∧ (∫ x in Ioi (0:ℝ),F i x)=tt ζ i:=by
    obtain ⟨I,E⟩:=raw_moment (mode_valid hi) 2
    refine ⟨I.const_mul _,?_⟩;dsimp only [F];rw [integral_const_mul,E];dsimp only [tt,T,mm]
    norm_num [Nat.factorial];ring
  have E:(fun x:ℝ=>sixV ζ x*(x:ℂ)^2)=fun x=>total modes (fun i=>F i x):=by
    funext x;rw [sixV,total_mul];apply total_congr_on;intro i hi;dsimp only [F];ring
  rw [E];obtain ⟨I,H⟩:=int_total modes F (μ:=volume.restrict (Ioi 0)) (fun i hi=>(one i hi).1)
  exact ⟨I,H.trans (total_congr_on _ _ _ (fun i hi=>(one i hi).2))⟩

theorem triangular_sqr_integral (ζ:ℂ):
    2*(∫ s in Ioi (0:ℝ),∫ y in Ioi (0:ℝ),triangular ζ s y^2)=kernel6 ζ:=by
  let v:=fun (i j:Mode)=>plusIdx i j
  let q:=pair (yy ζ) (tt ζ) mm
  have J (s:ℝ) : (∫ y in Ioi (0:ℝ),triangular ζ s y^2)=total modes (fun i=>total modes (fun j=>q i j*ex (v i j) s)):=by
    let F:=fun i j y=>(rowMode ζ i y*rowMode ζ j y)*ex (v i j) s
    have eq:(fun y=>triangular ζ s y^2)=fun y=>total modes (fun i=>total modes (fun j=>F i j y)):=by
      funext y;rw [pow_two,triangular,total_mul];apply total_congr_on;intro i hi;rw [mul_total];apply total_congr_on;intro j hj
      dsimp only [F,v];rw [←ex_product (mode_valid hi) (mode_valid hj)];ring
    rw [eq];apply (int_grid F _ ?_).2
    intro i hi j hj;obtain ⟨I,H⟩:=pair_integral ζ (mode_valid hi) (mode_valid hj)
    refine ⟨I.mul_const _,?_⟩;dsimp only [F];rw [integral_mul_const,H]
  simp_rw [J]
  have K (i:Mode) (hi:i∈modes) (j:Mode) (hj:j∈modes):
      IntegrableOn (fun s=>q i j*ex (v i j) s) (Ioi 0) volume ∧
      (∫ s in Ioi (0:ℝ),q i j*ex (v i j) s)=q i j*mm (v i j) 0:=by
    have H:=raw_moment (plus_valid (mode_valid hi) (mode_valid hj)) 0
    simp only [pow_zero,one_mul] at H;exact ⟨H.1.const_mul _,by rw [integral_const_mul,H.2]⟩
  exact congrArg (2*·) (int_grid (fun i j s=>q i j*ex (v i j) s) _ K).2
end KS.Stability.ForwardPhase