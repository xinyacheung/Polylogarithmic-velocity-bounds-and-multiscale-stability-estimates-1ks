import KS.Stability.Localization.FourthMollification
import Mathlib.Topology.Order.ProjIcc
open Set MeasureTheory
namespace KS.Stability
/-- A bounded continuous extension used only inside finite-measure
integration arguments. The restricted integrands agree on the true box. -/
theorem local_interaction_box_extension (u : ℝ→ℝ→ℝ) {a b l h : ℝ} (ab : a≤b) (lh : l≤h)
    (cu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc l h)) :
    ∃ U : ℝ→ℝ→ℝ,Continuous (Function.uncurry U) ∧ (∃ C : ℝ,0≤C ∧ ∀ t x,|U t x|≤C) ∧
      ∀ t∈Icc a b,∀ x∈Icc l h,U t x=u t x := by
  let f := fun t => (projIcc a b ab t : ℝ)
  let g := fun x => (projIcc l h lh x : ℝ)
  let U := fun t x => u (f t) (g x)
  let clip := fun z : ℝ×ℝ => (f z.1,g z.2)
  have cf : Continuous f := continuous_subtype_val.comp continuous_projIcc
  have cg : Continuous g := continuous_subtype_val.comp continuous_projIcc
  have cc : Continuous clip := (cf.comp continuous_fst).prodMk (cg.comp continuous_snd)
  have loc (z : ℝ×ℝ) : clip z∈Icc a b ×ˢ Icc l h := ⟨(projIcc a b ab z.1).2,(projIcc l h lh z.2).2⟩
  have cont : Continuous (Function.uncurry U) := cu.comp_continuous cc loc
  obtain ⟨C,hC⟩ := (((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn cu.abs).bddAbove)
  refine ⟨U,cont,⟨max 0 C,le_max_left ..,fun t x => ?_⟩,?_⟩
  · exact (hC ⟨clip (t,x),loc _,rfl⟩).trans (le_max_right ..)
  · intro t ht x hx
    dsimp only [U,f,g]; rw [projIcc_of_mem ab ht,projIcc_of_mem lh hx]
end KS.Stability