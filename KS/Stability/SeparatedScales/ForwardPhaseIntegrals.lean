import KS.Stability.SeparatedScales.ForwardPhaseMoments
import KS.Stability.Ritz.FiniteTailMode
open Complex Set MeasureTheory
namespace KS.Stability.ForwardPhase

noncomputable abbrev beta (i:Mode):ℂ:=ritzRate z i.1 i.2
noncomputable def ex (i:Mode) (x:ℝ):ℂ:=Complex.exp (-beta i*x)
noncomputable def rowMode (ζ:ℂ) (i:Mode) (x:ℝ):ℂ:=(tt ζ i+yy ζ i*x)*ex i x
noncomputable def rowFun (ζ:ℂ) (x:ℝ):ℂ:=total modes (fun i=>rowMode ζ i x)
noncomputable def triangular (ζ:ℂ) (s y:ℝ):ℂ:=total modes (fun i=>rowMode ζ i y*ex i s)
noncomputable def sixV (ζ:ℂ) (x:ℝ):ℂ:=total modes (fun i=>a ζ i.1 i.2*ex i x)

theorem beta_pos {i:Mode} {d:ℕ} (H:valid d i):0<(beta i).re:=by
  rw [beta,ritz_bin_rate_real z H.2.2];change 0<(i.1:ℝ)*(1/2)
  exact mul_pos (by exact_mod_cast H.1) (by norm_num)
theorem ex_product {i j:Mode} {d e:ℕ} (vi:valid d i) (vj:valid e j) (x:ℝ):
    ex i x*ex j x=ex (plusIdx i j) x:=by
  unfold ex beta plusIdx;dsimp;rw [ritz_rate_add z vi.2.2 vj.2.2,←Complex.exp_add];congr 1;ring

theorem int_total (l:List Mode) (f:Mode→ℝ→ℂ) {μ:Measure ℝ} (H:∀ i∈l,Integrable (f i) μ):
    Integrable (fun x=>total l (fun i=>f i x)) μ ∧ (∫ x,total l (fun i=>f i x) ∂μ)=total l (fun i=>∫ x,f i x ∂μ) := by
  induction l with
  | nil=>simp [total]
  | cons i l ih=>
    have h:=H i (by simp)
    obtain ⟨j,K⟩:=ih (fun u hu=>H u (List.mem_cons_of_mem _ hu))
    change Integrable (fun x=>f i x+total l (fun u=>f u x)) μ ∧ _
    refine ⟨h.add j,?_⟩
    change (∫ x,f i x+total l (fun u=>f u x) ∂μ)=_+_
    rw [integral_add h j,K];rfl

theorem total_congr_on {A:Type} [Add A] [Zero A] (l:List Mode) (f g:Mode→A)
    (H:∀ i∈l,f i=g i):total l f=total l g:=by
  unfold total;rw [List.map_congr_left H]

theorem total_add (l:List Mode) (f g:Mode→ℂ) :
    total l (fun i=>f i+g i)=total l f+total l g:=by
  induction l with
  | nil=>simp [total]
  | cons i l ih=>change (f i+g i)+total l (fun j=>f j+g j)=_+(_+_)
                 rw [ih];change _=(f i+total l f)+(g i+total l g);ring
theorem total_mul (l:List Mode) (f:Mode→ℂ) (b:ℂ) :
    total l f*b=total l (fun i=>f i*b):=by
  induction l with
  | nil=>simp [total]
  | cons i l ih=>change (f i+total l f)*b=f i*b+total l (fun j=>f j*b)
                 rw [add_mul,ih]
theorem mul_total (l:List Mode) (b:ℂ) (f:Mode→ℂ):
    b*total l f=total l (fun i=>b*f i):=by simpa only [mul_comm b] using total_mul l f b

theorem raw_moment {i:Mode} {d:ℕ} (vi:valid d i) (j:ℕ) :
    IntegrableOn (fun x:ℝ=>(x:ℂ)^j*ex i x) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),(x:ℂ)^j*ex i x)=mm i j :=
  ⟨ritz_laplace_integrable (beta_pos vi) j,ritz_laplace_moment (beta_pos vi) j⟩

theorem row_moment (ζ:ℂ) {i u:Mode} {d e:ℕ} (vi:valid d i) (vu:valid e u) (h:ℕ):
    let f:=fun x:ℝ=>(x:ℂ)^h*rowMode ζ i x*ex u x
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),f x)=lin (yy ζ) (tt ζ) mm i u h:=by
  intro f;let v:=plusIdx i u
  let F:=fun (j:ℕ) (x:ℝ)=>(x:ℂ)^j*ex v x
  have I (j:ℕ):IntegrableOn (F j) (Ioi 0) volume ∧ (∫ x in Ioi (0:ℝ),F j x)=mm v j:=raw_moment (plus_valid vi vu) j
  have E:f=fun x=>yy ζ i*F (h+1) x+tt ζ i*F h x:=by
    funext x;dsimp only [f,F,v,rowMode];rw [←ex_product vi vu,pow_succ];ring
  rw [E]
  have ix:= (I (h+1)).1.const_mul (yy ζ i);have iy:=(I h).1.const_mul (tt ζ i)
  refine ⟨ix.add iy,?_⟩;rw [integral_add ix iy,integral_const_mul,integral_const_mul,(I _).2,(I _).2];rfl

theorem pair_integral (ζ:ℂ) {i j:Mode} {d e:ℕ} (vi:valid d i) (vj:valid e j):
    let f:=fun x:ℝ=>rowMode ζ i x*rowMode ζ j x
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),f x)=pair (yy ζ) (tt ζ) mm i j:=by
  intro f;let F:=fun (h:ℕ) (x:ℝ)=>(x:ℂ)^h*rowMode ζ i x*ex j x
  have I (h:ℕ):IntegrableOn (F h) (Ioi 0) volume ∧ (∫ x in Ioi (0:ℝ),F h x)=lin (yy ζ) (tt ζ) mm i j h:=row_moment ζ vi vj h
  have E:f=fun x=>yy ζ j*F 1 x+tt ζ j*F 0 x:=by
    funext x;dsimp only [f,F];rw [show rowMode ζ j x=(tt ζ j+yy ζ j*x)*ex j x from rfl];ring
  rw [E]
  have ix:= (I 1).1.const_mul (yy ζ j);have iy:=(I 0).1.const_mul (tt ζ j)
  refine ⟨ix.add iy,?_⟩;rw [integral_add ix iy,integral_const_mul,integral_const_mul,(I _).2,(I _).2];rfl

end KS.Stability.ForwardPhase