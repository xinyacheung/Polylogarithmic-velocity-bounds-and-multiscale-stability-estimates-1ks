import KS.Stability.Ritz.FiniteCross
import KS.Stability.Ritz.GradientLp
import KS.Stability.Ritz.TailAC
import KS.Stability.Ritz.FiniteRankCross
open Set MeasureTheory Filter
namespace KS.Stability
/-- The measured script Bd2, global rank and its derivative supply the
cross term on every true finite complementary mesh. The finite Ritz
matrix does not enter this estimate. -/
theorem shock_ritz_script_cross (V D b g P : ℝ→ℝ) (N : ℕ) {h c : ℝ} (hp : 0<h) (cp : 0<c)
    (cv : Continuous V) (cd : Continuous D)
    (v0 : IntegrableOn V (Ioi 0)) (v1 : IntegrableOn (fun x=>x*V x) (Ioi 0))
    (v2 : IntegrableOn (fun x=>x^2*V x) (Ioi 0)) (d0 : IntegrableOn D (Ioi 0))
    (bm : MemLp b 2 ritzHalfMeasure) (dm : MemLp (deriv b) 2 ritzHalfMeasure) :
    let T0:=fun v=>(∫ x in Ici v,V x*(x-v)^2)+∫ x in Ici v,D x
    let T1:=fun v=>∫ x in Ici v,V x*(x-v)
    let TV:=fun v=>∫ x in Ici v,V x
    let M:=fun s=>s*(T1 s)^2+s*(T1 s+D s)^2+s^2*(T1 s+D s)*TV s+(s^3/3)*(TV s)^2
    let L:=(N:ℝ)*h
    let μ:=volume.restrict (Ioc (0:ℝ) L)
    let S:=fun z:ℝ×ℝ=>shockRitzKernel T0 T1 z.1 z.2
    let norm:=fun (μ : Measure ℝ) (f : ℝ→ℝ)=>Real.sqrt (∫ x,(f x)^2 ∂μ)
    Measurable T1 → Measurable TV → Integrable M ritzHalfMeasure →
    AbsolutelyContinuousOnInterval b 0 L → MemLp P 2 μ →
    IntervalIntegrable g volume 0 L → IntervalIntegrable (fun x=>(g x)^2) volume 0 L →
    (∀ i<N,(∫ s in (i:ℝ)*h..((i:ℝ)+1)*h,g s)=0) →
    |(∫ t,P t*(∫ s,S (s,t)*g s ∂μ) ∂μ)-(∫ s,b s*g s ∂μ)*(∫ s,b s*P s ∂μ)/c|≤
      (h/2)*(Real.sqrt (∫ s,M s ∂ritzHalfMeasure)+norm ritzHalfMeasure (deriv b)*norm ritzHalfMeasure b/c)*norm μ g*norm μ P :=by
  intro T0 T1 TV M L μ S norm mt mv mi ac pm i1 i2 zero
  let K:=fun z : ℝ×ℝ=>shockRitzKernelGradient T1 D TV z.1 z.2
  obtain ⟨km,kmass⟩:=shock_ritz_gradient_Lp T1 D TV mt cd.measurable mv mi
  have lp : 0≤L:=by dsimp only [L];positivity
  have leμ : μ≤ritzHalfMeasure:=Measure.restrict_mono_set (μ:=volume) (show Ioc (0:ℝ) L⊆Ioi 0 from fun _ hx=>hx.1)
  have lep:=Measure.prod_mono leμ leμ
  have kk : Real.sqrt (∫ z:ℝ×ℝ,(K z)^2 ∂μ.prod μ)≤Real.sqrt (∫ s,M s ∂ritzHalfMeasure):=by
    rw [←kmass];exact Real.sqrt_le_sqrt (integral_mono_measure lep (Eventually.of_forall (fun _=>sq_nonneg _)) km.integrable_sq)
  have nsub (a : ℝ→ℝ) (am : MemLp a 2 ritzHalfMeasure) : norm μ a≤norm ritzHalfMeasure a:=
    Real.sqrt_le_sqrt (integral_mono_measure leμ (Eventually.of_forall (fun _=>sq_nonneg _)) am.integrable_sq)
  have d (s:ℝ) (sp:0<s):=shock_ritz_tail_derivatives V D cv cd v0 v1 v2 d0 sp
  obtain ⟨ac0,ac1⟩:=shock_ritz_tail_AC V D cv cd v0 v1 v2 d0 lp
  have H:=shock_ritz_finite_cross T0 T1 D TV g P N hp ac0 ac1 (fun s h=>(d s h).1) (fun s h=>(d s h).2)
    i1 i2 zero (km.mono_measure lep) pm
  have R:=shock_ritz_finite_rank_cross b g P N hp cp ac (bm.mono_measure leμ) (dm.mono_measure leμ) pm i1 i2 zero
  have rb:=mul_le_mul (nsub _ dm) (nsub _ bm) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let fac:=(h/2)*norm μ g*norm μ P
  have fac0 : 0≤fac:=by dsimp only [fac,norm];positivity
  refine (abs_sub _ _).trans ((add_le_add H R).trans ?_)
  have grow:=mul_le_mul_of_nonneg_right (add_le_add kk (div_le_div_of_nonneg_right rb cp.le)) fac0
  dsimp only [fac] at grow
  change _≤_ at grow
  dsimp only [norm,K] at grow ⊢
  linarith only [grow]
end KS.Stability