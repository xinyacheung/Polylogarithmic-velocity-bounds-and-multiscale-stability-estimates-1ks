import KS.Stability.Localization.ActualLimitLowerContactWithShifts
import KS.Stability.Estimates.TerminalParentContactFromBalances
import KS.Stability.Estimates.TerminalParentParabolaExtension
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace KS.Stability
/-- Gibbs balances for the genuine L4 limit on the full compactness
receiver imply every lower contact used by the true parent contraction. -/
theorem local_quadratic_contact_from_joint_gibbs (F : ℝ×ℝ→ℝ) (cf : Continuous F) :
    let μ := (volume.restrict (Ioc (-1:ℝ) 0)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    ∀ w : Lp ℝ 4 μ,
      TerminalGibbsBalances (-1) 0 (-(1/2)) (1/2) F (fun t x => w (t,x)) → KSQuadraticLowerContact F := by
  intro μ w balances t ht x hx T hT ε hε z hz K ψ below eq V P dt dx
  have ht' : z.1<t := hz.1.2.trans hT
  have box : z∈Ioo (-1:ℝ) 0 ×ˢ Ioo (-(1/2):ℝ) (1/2) := ⟨⟨by linarith only [hz.1.1],ht'.trans_le ht.2⟩,
    ⟨by linarith only [hz.2.1],by linarith only [hz.2.2]⟩⟩
  obtain ⟨ψ',hs,agree⟩ := actual_terminal_parabola_smooth_extension z t x ε K ht'
  change ψ'=ᶠ[𝓝 z] Function.uncurry ψ at agree
  have q₀ : ψ' z=F z := agree.eq_of_nhds.trans eq
  have H : ∀ᶠ y in 𝓝 z,ψ' y≤F y := by
    filter_upwards [agree,(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz] with y he hy
    exact he.trans_le (below y ⟨mem_Icc_of_Ioo hy.1,mem_Icc_of_Ioo hy.2⟩)
  have htE : (fun y => ψ' (y,z.2))=ᶠ[𝓝 z.1] fun y => ψ y z.2 :=
    (continuousAt_id.prodMk continuousAt_const) agree
  have hxE : (fun y => ψ' (z.1,y))=ᶠ[𝓝 z.2] ψ z.1 := (continuousAt_const.prodMk continuousAt_id) agree
  exact actual_terminal_no_negative_contact (-1) 0 (-(1/2)) (1/2) F (fun t x => w (t,x)) (Lp.memLp w)
    balances z box ψ' cf.continuousAt hs q₀ H V P (dt.congr_of_eventuallyEq htE) (dx.congr_of_eventuallyEq hxE)
end KS.Stability
