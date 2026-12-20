import KS.Stability.Ritz.PhysicalRankTail
import KS.Stability.Ritz.RankLinear
open Set MeasureTheory Filter
namespace KS.Stability
/-- Curvature on the positive half line can be arbitrary at and below
zero. This gives the global rank error on the actual uncut input. -/
theorem shock_ritz_uncut_rank (v d g:ℝ→ℝ) (odd:Bool) (vm:Measurable v) (dm:Measurable d)
    (gm:Measurable g) (gi:MemLp g 2 ritzHalfMeasure)
    (loc:∀ x≥0,IntervalIntegrable g volume 0 x) (iv:IntegrableOn (fun x=>|v x| *(1+x^3)) (Ioi 0))
    (id:IntegrableOn (fun x=>|d x| *(1+x)) (Ioi 0)) :
    let μ:=ritzHalfMeasure
    let b:=shockRitzFreeRow v d odd
    let n:=Real.sqrt (∫ s,(g s)^2 ∂μ)
    Integrable (fun s=>b s*g s) μ ∧
    |∫ s,b s*g s ∂μ|≤((∫ x in Ioi (0:ℝ),|v x| *(1+x^3))+(if odd then ∫ x in Ioi (0:ℝ),|d x| *(1+x) else 0))*n:=by
  intro μ b n
  let G:=(Ioi (0:ℝ)).indicator g
  have good : ∀ᵐ s ∂μ,0<s:=ae_restrict_mem measurableSet_Ioi
  have eq : G=ᵐ[μ] g:=good.mono (fun x hx=>indicator_of_mem hx g)
  have Gmem : MemLp G 2 μ:=gi.ae_eq eq.symm
  have localG (x:ℝ) (hx:0≤x) : IntervalIntegrable G volume 0 x:=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp (loc x hx)).congr_fun _ measurableSet_Ioc
    intro s hs;exact (indicator_of_mem (show s∈Ioi (0:ℝ) from hs.1) g).symm
  have H:=shock_ritz_physical_rank_tail v d G odd (L:=0) le_rfl vm dm (gm.indicator measurableSet_Ioi) Gmem localG
    (fun s hs=>indicator_of_notMem (show s∉Ioi (0:ℝ) from not_lt.mpr hs) g) iv id
  have row : (fun s=>b s*G s)=ᵐ[μ] (fun s=>b s*g s):=eq.mono (fun s hs=>congrArg (fun u=>b s*u) hs)
  have norm : (∫ s,(G s)^2 ∂μ)=∫ s,(g s)^2 ∂μ:=integral_congr_ae (eq.mono (fun s hs=>congrArg (fun u:ℝ=>u^2) hs))
  obtain ⟨int,pay⟩:=H
  change |∫ s,b s*G s ∂μ|≤_*Real.sqrt (∫ s,(G s)^2 ∂μ) at pay
  rw [integral_congr_ae row,norm] at pay
  exact ⟨int.congr row,pay⟩
end KS.Stability