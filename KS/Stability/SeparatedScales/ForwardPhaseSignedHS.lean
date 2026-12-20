import KS.Stability.Estimates.ShellTimeCauchy
import Mathlib.MeasureTheory.Integral.Prod
open Set MeasureTheory Filter
namespace KS.Stability.ForwardPhase

noncomputable def tensor (r:ℝ→ℝ) (p:ℝ×ℝ):ℝ:=r p.1*r p.2
theorem tensor_L2 {μ:Measure ℝ} [SFinite μ] (r:ℝ→ℝ) (rm:Measurable r) (rr:MemLp r 2 μ):
    MemLp (tensor r) 2 (μ.prod μ) ∧ (∫ p,tensor r p^2 ∂μ.prod μ)=(∫ s,r s^2 ∂μ)^2:=by
  have E (p:ℝ×ℝ):tensor r p^2=r p.1^2*r p.2^2:=mul_pow .. 
  refine ⟨(memLp_two_iff_integrable_sq ((rm.comp measurable_fst).mul (rm.comp measurable_snd)).aestronglyMeasurable).mpr ?_,?_⟩
  · change Integrable (fun p=>tensor r p^2) (μ.prod μ)
    simp_rw [E];exact rr.integrable_sq.mul_prod rr.integrable_sq
  · simp_rw [E];rw [integral_prod_mul (μ:=μ) (ν:=μ) (fun s=>r s^2) (fun s=>r s^2),pow_two]

theorem signed_HS {μ:Measure ℝ} [SFinite μ] (K:ℝ×ℝ→ℝ) (r g:ℝ→ℝ) {c:ℝ}
    (_cp:0<c) (rm:Measurable r) (gm:Measurable g) (k2:MemLp K 2 (μ.prod μ)) (r2:MemLp r 2 μ) (g2:MemLp g 2 μ)
    (price:(∫ p,K p^2 ∂μ.prod μ)-2*(∫ p,r p.1*K p*r p.2 ∂μ.prod μ)/c+(∫ x,r x^2 ∂μ)^2/c^2≤0.64):
    |(∫ p,K p*g p.1*g p.2 ∂μ.prod μ)-(∫ x,r x*g x ∂μ)^2/c|≤0.8*(∫ x,g x^2 ∂μ):=by
  let ν:=μ.prod μ
  let R:=tensor r;let G:=tensor g
  let H:=fun p=>K p-R p/c
  have ⟨RR,Rs⟩:=tensor_L2 r rm r2
  have ⟨GG,Gs⟩:=tensor_L2 g gm g2
  have hr:MemLp H 2 ν:=by
    have X:=RR.const_mul c⁻¹
    exact (k2.sub X).ae_eq (Eventually.of_forall (fun p=>by dsimp only [H,R];change K p-c⁻¹*tensor r p=_;ring))
  have cross:Integrable (fun p=>r p.1*K p*r p.2) ν:=by
    have J:=memLp_one_iff_integrable.mp (k2.fun_mul (r:=1) RR)
    exact J.congr (Eventually.of_forall (fun p=>by dsimp [tensor];ring))
  have Eq (p:ℝ×ℝ):H p^2=K p^2+(-2/c)*(r p.1*K p*r p.2)+(1/c^2)*R p^2:=by
    dsimp [H,R,tensor];ring
  have C: (∫ p,H p^2 ∂ν)≤0.64:=by
    simp_rw [Eq]
    have C1:Integrable (fun p=> -2/c*(r p.1*K p*r p.2)) ν:=cross.const_mul _
    have C2:Integrable (fun p=>(1/c^2)*R p^2) ν:=RR.integrable_sq.const_mul _
    have C3:Integrable (fun p=>K p^2+(-2/c)*(r p.1*K p*r p.2)) ν:=k2.integrable_sq.add C1
    rw [integral_add C3 C2,integral_add k2.integrable_sq C1,integral_const_mul,integral_const_mul]
    rw [show (∫ p,R p^2 ∂ν)=_ from Rs]
    convert price using 1; ring
  have both:=memLp_one_iff_integrable.mp (hr.fun_mul (r:=1) GG)
  have pay:=shell_time_cauchy ν (fun p=>H p*G p) (fun p=>|H p|) (fun p=>|G p|) 1 zero_le_one both hr.norm GG.norm
    (Eventually.of_forall (fun _=>abs_nonneg _)) (Eventually.of_forall (fun _=>abs_nonneg _)) (Eventually.of_forall (fun p=>by simp [abs_mul]))
  simp only [one_mul,sq_abs] at pay
  have bound:Real.sqrt (∫ p,H p^2 ∂ν)≤0.8:=(Real.sqrt_le_iff).mpr ⟨by norm_num,C.trans (by norm_num)⟩
  have E0:0≤∫ x,g x^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have Gr:Real.sqrt (∫ p,G p^2 ∂ν)=∫ x,g x^2 ∂μ:=by rw [show (∫ p,G p^2 ∂ν)=_ from Gs,Real.sqrt_sq E0]
  have Kr:=memLp_one_iff_integrable.mp (k2.fun_mul (r:=1) GG)
  have RG:=memLp_one_iff_integrable.mp (RR.fun_mul (r:=1) GG)
  have calcG:(∫ p,H p*G p ∂ν)=(∫ p,K p*g p.1*g p.2 ∂ν)-(∫ x,r x*g x ∂μ)^2/c:=by
    have A (p:ℝ×ℝ):H p*G p=K p*G p-(1/c)*(R p*G p):=by dsimp only [H];ring
    have B (p:ℝ×ℝ):R p*G p=(r p.1*g p.1)*(r p.2*g p.2):=by dsimp [R,G,tensor];ring
    have D (p:ℝ×ℝ):K p*G p=K p*g p.1*g p.2:=by dsimp [G,tensor];ring
    simp_rw [A];have J:Integrable (fun p=>(1/c)*(R p*G p)) ν:=RG.const_mul _
    have I:Integrable (fun p=>K p*G p) ν:=Kr
    rw [integral_sub I J,integral_const_mul];simp_rw [B];rw [show (∫ p,K p*G p ∂ν)=(∫ p,K p*g p.1*g p.2 ∂ν) from integral_congr_ae (Eventually.of_forall D)]
    rw [show (∫ p,(r p.1*g p.1)*(r p.2*g p.2) ∂ν)=_ from integral_prod_mul (μ:=μ) (ν:=μ) (fun s=>r s*g s) (fun s=>r s*g s)]
    ring
  rw [calcG,Gr] at pay
  exact pay.trans (mul_le_mul_of_nonneg_right bound E0)
end KS.Stability.ForwardPhase
