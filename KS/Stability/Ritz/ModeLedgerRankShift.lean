import KS.Stability.Ritz.SchurTruncation
open Set MeasureTheory Filter
namespace KS.Stability.RitzModeLedger

theorem rank_shift_bound (V D W J g : ℝ→ℝ) (odd : Bool)
    (vp:∀ j≤2,IntegrableOn (fun x=>V x*x^j) (Ioi 0))
    (wp:∀ j≤2,IntegrableOn (fun x=>W x*x^j) (Ioi 0))
    (di:IntegrableOn D (Ioi 0)) (ji:IntegrableOn J (Ioi 0)) :
    let μ:=ritzHalfMeasure
    let v:=fun x=>V x-W x
    let d:=fun x=>D x-J x
    let b:=shockRitzFreeRow V D odd
    let b0:=shockRitzFreeRow W J odd
    let c:=shockRitzFreeScalar V D odd
    let E:=∫ s,(g s)^2 ∂μ
    MemLp b0 2 μ → MemLp g 2 μ → Real.sqrt (∫ s,(b0 s)^2 ∂μ)≤48 →
    0.38≤c → Integrable (fun s=>shockRitzFreeRow v d odd s*g s) μ →
    |∫ s,shockRitzFreeRow v d odd s*g s ∂μ|≤(16/10^12)*Real.sqrt E →
    ((∫ s,b s*g s ∂μ)/c)^2≤17000*E := by
  intro μ v d b b0 c E bi gi bn cp ri rpay
  obtain ⟨rl,_⟩:=shock_ritz_rank_linear V D W J odd vp wp di ji
  have good : ∀ᵐ s ∂μ,0<s:=ae_restrict_mem measurableSet_Ioi
  have row : (fun s=>shockRitzFreeRow v d odd s*g s+b0 s*g s)=ᵐ[μ] (fun s=>b s*g s):=by
    filter_upwards [good] with s hs
    rw [rl s hs];dsimp only [b0,b];ring
  have i0:=memLp_one_iff_integrable.mp (bi.fun_mul (r:=1) gi)
  have beta:=shell_time_cauchy μ (fun s=>b0 s*g s) (fun s=>|b0 s|) (fun s=>|g s|) 1 zero_le_one
    i0 bi.norm gi.norm (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun _=>abs_nonneg _)
    (Eventually.of_forall fun _=>by simp [abs_mul])
  simp only [one_mul,sq_abs] at beta
  have n0:=Real.sqrt_nonneg E
  have e0 : 0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  have paid : |∫ s,b s*g s ∂μ|≤49*Real.sqrt E:=by
    rw [←integral_congr_ae row,integral_add ri i0]
    apply (abs_add_le ..).trans
    have X:=mul_le_mul_of_nonneg_right bn n0
    linarith only [rpay,beta,X,n0]
  have pc : 0<c:=by linarith
  have shifted : |(∫ s,b s*g s ∂μ)/c|≤129*Real.sqrt E := by
    rw [abs_div,abs_of_pos pc]
    apply (div_le_iff₀ pc).mpr
    have T:=mul_le_mul_of_nonneg_right cp n0
    linarith only [paid,T,n0]
  have G := mul_self_le_mul_self (abs_nonneg _) shifted
  rw [←sq, sq_abs] at G
  nlinarith only [G,Real.sq_sqrt e0,e0]

end KS.Stability.RitzModeLedger
