import KS.Stability.SeparatedScales.ForwardPhaseReality
import KS.Stability.SeparatedScales.ForwardPhaseHalfForm
import KS.Stability.Ritz.TriangleKernel
import KS.Stability.Ritz.FreeTraceCoefficients
open Complex Set MeasureTheory
namespace KS.Stability.ForwardPhase

noncomputable def sixTail (ζ:ℂ) (u:ℝ) (j:ℕ):ℝ:=∫ x in Ioi u,(sixV ζ x).re*(x-u)^j

theorem six_tail_moment (ζ:ℂ) (u:ℝ) (j:ℕ) :
    IntegrableOn (fun x:ℝ=>(sixV ζ x).re*(x-u)^j) (Ioi u) ∧
    Complex.ofReal (sixTail ζ u j)=total modes (fun i=>a ζ i.1 i.2*mm i j*ex i u):=by
  let F:=fun (i:Mode) (x:ℝ)=>a ζ i.1 i.2*(((x-u:ℝ):ℂ)^j*ex i x)
  let f:=fun x:ℝ=>(sixV ζ x).re*(x-u)^j
  have H (i:Mode) (hi:i∈modes):IntegrableOn (F i) (Ioi u) volume ∧
      (∫ x in Ioi u,F i x)=a ζ i.1 i.2*mm i j*ex i u:=by
    have B:=ritz_shifted_integrable (beta_pos (mode_valid hi)) u j
    have M:=ritz_shifted_moment (beta_pos (mode_valid hi)) u j
    refine ⟨B.const_mul _,?_⟩;dsimp only [F];rw [integral_const_mul]
    change (∫ x in Ioi u,((x-u:ℝ):ℂ)^j*ex i x)=_ at M
    rw [M];unfold mm ex;ring
  have E (x:ℝ):((f x:ℝ):ℂ)=total modes (fun i=>F i x):=by
    dsimp only [f];rw [Complex.ofReal_mul,Complex.ofReal_pow,six_cast,sixV,total_mul]
    apply total_congr_on;intro i hi;dsimp only [F];ring
  obtain ⟨I,Q⟩:=int_total modes F (μ:=volume.restrict (Ioi u)) (fun i hi=>(H i hi).1)
  have J:IntegrableOn (fun x:ℝ=>(f x:ℂ)) (Ioi u) volume:=by
    change Integrable (fun x:ℝ=>(f x:ℂ)) (volume.restrict (Ioi u));simp_rw [E];exact I
  refine ⟨J.re,?_⟩
  change Complex.ofReal (∫ x in Ioi u,f x)=_
  rw [←integral_complex_ofReal (μ:=volume.restrict (Ioi u)) (f:=f)]
  simp_rw [E];exact Q.trans (total_congr_on _ _ _ (fun i hi=>(H i hi).2))

theorem t_moment (ζ:ℂ) (i:Mode):a ζ i.1 i.2*mm i 2=tt ζ i:=by dsimp only [tt,T,mm];norm_num [Nat.factorial];ring
theorem y_moment (ζ:ℂ) (i:Mode):a ζ i.1 i.2*mm i 1=yy ζ i:=by dsimp only [yy,Y,mm];norm_num [Nat.factorial];ring

theorem slope_tails (ζ:ℂ) (s y:ℝ) :
    rowFun ζ s=Complex.ofReal (sixTail ζ s 2+s*sixTail ζ s 1) ∧
    triangular ζ s y=Complex.ofReal (sixTail ζ (s+y) 2+y*sixTail ζ (s+y) 1) := by
  have M (x:ℝ):Complex.ofReal (sixTail ζ x 2)=total modes (fun i=>tt ζ i*ex i x) ∧
      Complex.ofReal (sixTail ζ x 1)=total modes (fun i=>yy ζ i*ex i x):=by
    exact ⟨(six_tail_moment ζ x 2).2.trans (total_congr_on _ _ _ (fun i _=>by rw [t_moment])),
      (six_tail_moment ζ x 1).2.trans (total_congr_on _ _ _ (fun i _=>by rw [y_moment]))⟩
  constructor
  · rw [Complex.ofReal_add,Complex.ofReal_mul,(M s).1,(M s).2,mul_total,←total_add]
    apply total_congr_on;intro i hi;dsimp only [rowMode];ring
  · rw [Complex.ofReal_add,Complex.ofReal_mul,(M _).1,(M _).2,mul_total,←total_add]
    apply total_congr_on;intro i hi
    have E:ex i (s+y)=ex i s*ex i y:=by unfold ex;push_cast;rw [mul_add,Complex.exp_add]
    dsimp only [rowMode];rw [E];ring

end KS.Stability.ForwardPhase