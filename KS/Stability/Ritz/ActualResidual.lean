import KS.Stability.Ritz.PotentialTruncation
import KS.Stability.Ritz.OmittedMoment
open Set MeasureTheory Finset Complex
namespace KS.Stability
private theorem mode_cont (l:List RitzMode) (j:ℕ) : Continuous (fun x:ℝ=>RitzMode.value l x j):=by
  induction l with
  | nil=>simp [RitzMode.value,continuous_const]
  | cons a t ih=>
    change Continuous (fun x:ℝ=>a.eval x j+RitzMode.value t x j)
    apply Continuous.add _ ih;dsimp only [RitzMode.eval];fun_prop
/-- The measured physical true-minus-32-layer residuals, including the
small diffusion correction in V. All integer moments are obtained from
the same physical series and the same protected frequency. -/
theorem shock_ritz_actual_residual (ε:ℝ) (z ζ:ℂ) (ep:0≤ε) (small:ε≤1/10^19)
    (zl:49/100≤z.re) (zu:z.re≤1) (zcap:‖z‖≤101/100) (cap:‖ζ‖≤1/2)
    (bound:∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n) :
    let l:=ritzTrueLayer ε z ζ
    let P:=fun (p:ℕ) (y:ℝ)=>(-1+(∑' n,shockSpatialLayer ε z ζ 0 n y).re)^p
    let F:=fun (p j:ℕ) (x:ℝ)=>iteratedDeriv j (P p) x
    let S:=fun (p j:ℕ) (x:ℝ)=>(∑ n∈range 33,RitzMode.value (RitzMode.powerLayer l p n) x j).re
    let V:=fun (f:ℕ→ℕ→ℝ→ℝ) x=> -(3/40)*f 4 4 x-f 1 1 x/2+(3/40)*f 5 1 x-(3/40)*ε*f 4 2 x
    let D:=fun (f:ℕ→ℕ→ℝ→ℝ) x=>(3/10)*f 4 2 x
    let v:=fun x=>V F x-V S x
    let d:=fun x=>D F x-D S x
    Measurable v ∧ Measurable d ∧ ∀ j:ℕ,
    IntegrableOn (fun x=>|v x| *x^j) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),|v x| *x^j)≤(245/10^12)*((j.factorial:ℝ)/16^(j+1)) ∧
    IntegrableOn (fun x=>|d x| *x^j) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),|d x| *x^j)≤(88/10^14)*((j.factorial:ℝ)/16^(j+1)):=by
  intro l P F S V D v d
  have sm (p j:ℕ) : Continuous (S p j):=by
    apply Complex.continuous_re.comp
    exact continuous_finsetSum _ (fun n _=>mode_cont _ j)
  have fm (p j:ℕ) : Measurable (F p (j+1)):=by dsimp only [F];rw [iteratedDeriv_succ];exact measurable_deriv _
  have f44:=fm 4 3;have f11:=fm 1 0;have f51:=fm 5 0;have f42:=fm 4 1
  have vm:Measurable v:=by dsimp only [v,V];fun_prop (disch:=first | exact f44 | exact f11 | exact f51 | exact f42 | apply Continuous.measurable;apply sm)
  have dm:Measurable d:=by dsimp only [d,D];fun_prop (disch:=first | exact f42 | apply Continuous.measurable;apply sm)
  have point (x:ℝ) (hx:0<x) : |v x|≤(245/10^12)*Real.exp (-16*x) ∧ |d x|≤(88/10^14)*Real.exp (-16*x):=by
    have H:=ritz_potential_truncation ε z ζ ep (by linarith) zu zcap cap bound x hx.le
    have ex : Real.exp (-33*z.re*x)≤Real.exp (-16*x):=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [zl]) hx.le)
    let e:=ritzTailPrice
    have av : (3/40)*(e 4 4+e 5 1+ε*e 4 2)+e 1 1/2≤245/10^12:=by
      have E : 0≤e 4 2:=by norm_num [e,ritzTailPrice]
      have h:=mul_le_mul_of_nonneg_right small E
      norm_num [e,ritzTailPrice] at h ⊢;linarith
    have ad : (3/10)*e 4 2≤88/10^14:=by norm_num [e,ritzTailPrice]
    exact ⟨H.1.trans (mul_le_mul av ex (Real.exp_pos _).le (by norm_num)),H.2.trans (mul_le_mul ad ex (Real.exp_pos _).le (by norm_num))⟩
  refine ⟨vm,dm,?_⟩
  intro j
  have hv:=shock_ritz_omitted_moment v vm (by norm_num : (0:ℝ)≤245/10^12) (by norm_num : (0:ℝ)<16) (fun x hx=>(point x hx).1) j
  have hd:=shock_ritz_omitted_moment d dm (by norm_num : (0:ℝ)≤88/10^14) (by norm_num : (0:ℝ)<16) (fun x hx=>(point x hx).2) j
  exact ⟨hv.1,hv.2,hd.1,hd.2⟩
end KS.Stability