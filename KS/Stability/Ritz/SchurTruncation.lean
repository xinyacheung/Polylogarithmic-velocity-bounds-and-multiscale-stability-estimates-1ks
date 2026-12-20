import KS.Stability.Ritz.ResidualFunctionals
import KS.Stability.Ritz.RankPerturbation
import KS.Stability.Estimates.ShellTimeCauchy
open Set MeasureTheory Filter
namespace KS.Stability
/-- The nonaffine half-line Schur comparison uses the exact same
curvature for the true and truncated profiles. The norm and the scalar
reference denominator are both those of the nominal truncated row. -/
theorem shock_ritz_schur_truncation (V D W J g:ℝ→ℝ) (odd:Bool)
    (wmeas:Measurable W) (jmeas:Measurable J) (gm:Measurable g) (gi:MemLp g 2 ritzHalfMeasure)
    (loc:∀ x≥0,IntervalIntegrable g volume 0 x)
    (vp:∀ j≤2,IntegrableOn (fun x=>V x*x^j) (Ioi 0)) (wp:∀ j≤2,IntegrableOn (fun x=>W x*x^j) (Ioi 0))
    (di:IntegrableOn D (Ioi 0)) (ji:IntegrableOn J (Ioi 0))
    (iw:IntegrableOn (fun x=>|W x| *x^3) (Ioi 0)) (ij:IntegrableOn (fun x=>|J x| *x) (Ioi 0))
    (bi:MemLp (shockRitzFreeRow W J odd) 2 ritzHalfMeasure) {cmin:ℝ} (cp:0<cmin) :
    let μ:=ritzHalfMeasure
    let R:=fun x=>∫ s,ritzRamp x s*g s ∂μ
    let S:=fun x=>∫ s,ritzStep x s*g s ∂μ
    let E:=∫ s,(g s)^2 ∂μ
    let n:=Real.sqrt E
    let c:=shockRitzFreeScalar V D odd
    let c0:=shockRitzFreeScalar W J odd
    let _b:=shockRitzFreeRow V D odd
    let b0:=shockRitzFreeRow W J odd
    let bn:=Real.sqrt (∫ s,(b0 s)^2 ∂μ)
    let e:ℝ:=16/10^12
    let v:=fun x=>V x-W x
    let d:=fun x=>D x-J x
    let form:=fun (A B:ℝ→ℝ)=>(∫ x,A x*(R x)^2 ∂μ)+(∫ x,B x*(S x)^2 ∂μ)-
      (∫ s,shockRitzFreeRow A B odd s*g s ∂μ)^2/shockRitzFreeScalar A B odd
    cmin+e≤c0 → |shockRitzFreeScalar v d odd|≤e →
    Integrable (fun s=>shockRitzFreeRow v d odd s*g s) μ →
    |∫ s,shockRitzFreeRow v d odd s*g s ∂μ|≤e*n →
    Integrable (fun x=>v x*(R x)^2) μ → Integrable (fun x=>d x*(S x)^2) μ →
    |(∫ x,v x*(R x)^2 ∂μ)+(∫ x,d x*(S x)^2 ∂μ)|≤(11/10^15)*E →
    cmin≤c ∧ |form V D-form W J|≤(11/10^15+e*(2*bn+e)/cmin+bn^2*e/(cmin*c0))*E:=by
  intro μ R S E n c c0 b b0 bn e v d form cpay sc ri rpay vi dj qpay
  obtain ⟨rl,cl⟩:=shock_ritz_rank_linear V D W J odd vp wp di ji
  have ep : 0≤e:=by norm_num [e]
  change shockRitzFreeScalar v d odd=c-c0 at cl
  rw [cl] at sc
  have ct : cmin≤c:=by linarith only [cpay,(abs_le.mp sc).1]
  have dp:0<c0:=by linarith only [cp,cpay,ep]
  have good : ∀ᵐ s ∂μ,0<s:=ae_restrict_mem measurableSet_Ioi
  have row : (fun s=>shockRitzFreeRow v d odd s*g s+b0 s*g s)=ᵐ[μ] (fun s=>b s*g s):=by
    filter_upwards [good] with s hs
    rw [rl s hs];dsimp only [b0,b];ring
  have i0:=memLp_one_iff_integrable.mp (bi.fun_mul (r:=1) gi)
  have eqb : (∫ s,b s*g s ∂μ)-(∫ s,b0 s*g s ∂μ)=∫ s,shockRitzFreeRow v d odd s*g s ∂μ:=by
    rw [←integral_congr_ae row,integral_add ri i0];ring
  have beta:=shell_time_cauchy μ (fun s=>b0 s*g s) (fun s=>|b0 s|) (fun s=>|g s|) 1 zero_le_one
    i0 bi.norm gi.norm (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun _=>abs_nonneg _)
    (Eventually.of_forall fun _=>by simp [abs_mul])
  simp only [one_mul,sq_abs] at beta
  have rank:=shock_ritz_rank_perturbation cp ct dp (Real.sqrt_nonneg _) ep ep (Real.sqrt_nonneg _) (by rw [eqb];exact rpay) beta sc
  have normsq : n^2=E:=Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))
  change _≤(e*(2*bn+e)/cmin+bn^2*e/(cmin*c0))*n^2 at rank
  rw [normsq] at rank
  have ref:=shock_ritz_omitted_form W J g wmeas jmeas gm gi loc iw ij
  have vv : (∫ x,V x*(R x)^2 ∂μ)=(∫ x,v x*(R x)^2 ∂μ)+(∫ x,W x*(R x)^2 ∂μ):=by
    rw [←integral_add vi ref.1];apply integral_congr_ae;filter_upwards with x;dsimp only [v];ring
  have dd : (∫ x,D x*(S x)^2 ∂μ)=(∫ x,d x*(S x)^2 ∂μ)+(∫ x,J x*(S x)^2 ∂μ):=by
    rw [←integral_add dj ref.2.1];apply integral_congr_ae;filter_upwards with x;dsimp only [d];ring
  refine ⟨ct,?_⟩
  have id : form V D-form W J=((∫ x,v x*(R x)^2 ∂μ)+(∫ x,d x*(S x)^2 ∂μ))-
      ((∫ s,b s*g s ∂μ)^2/c-(∫ s,b0 s*g s ∂μ)^2/c0):=by dsimp only [form,b,b0,c,c0];rw [vv,dd];ring
  rw [id]
  exact (abs_sub _ _).trans ((add_le_add qpay rank).trans_eq (by ring))
end KS.Stability
