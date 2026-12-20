import KS.Stability.DeepWings.ActualMeasurablePhase
open Set MeasureTheory SchwartzMap
namespace KS.Stability

/-- Measurable phase selection uses only the actual protected
time–phase rectangle. The extension used in the proof is constant
beyond its sides, and consumes no exterior KS data. -/
theorem actual_deep_wing_measurable_least_phase_on_rect (F : ℝ → ℝ → ℝ)
    {a b l r : ℝ} (ab : a≤b) (lr : l≤r)
    (Fc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc l r)) :
    ∃ p : ℝ → ℝ,Measurable p ∧ ∀ t∈Icc a b,p t∈Icc l r ∧
      (∀ y∈Icc l r,F t (p t)≤F t y) ∧
      ∀ y∈Icc l r,(∀ z∈Icc l r,F t y≤F t z) → p t≤y := by
  let G := fun t y => F (projIcc a b ab t) (projIcc l r lr y)
  let C := fun z : ℝ×ℝ => ((projIcc a b ab z.1).val,(projIcc l r lr z.2).val)
  have Ct : Continuous C := ((continuous_subtype_val.comp (continuous_projIcc (h:=ab))).comp continuous_fst).prodMk
    ((continuous_subtype_val.comp (continuous_projIcc (h:=lr))).comp continuous_snd)
  have GC : Continuous (Function.uncurry G) := continuousOn_univ.mp
    (Fc.comp Ct.continuousOn (fun p _ => ⟨(projIcc a b ab p.1).property,(projIcc l r lr p.2).property⟩))
  obtain ⟨p,pm,good⟩ := actual_deep_wing_measurable_least_phase G GC a b l r lr
  have id (t y : ℝ) (ht : t∈Icc a b) (hy : y∈Icc l r) : G t y=F t y := by
    dsimp only [G]
    rw [projIcc_of_mem ab ht,projIcc_of_mem lr hy]
  refine ⟨p,pm,fun t ht => ⟨(good t ht).1,?_,?_⟩⟩
  · intro y hy
    have H := (good t ht).2.1 y hy
    rwa [id t _ ht (good t ht).1,id t y ht hy] at H
  · intro y hy hu
    exact (good t ht).2.2 y hy (fun z hz => by rw [id t y ht hy,id t z ht hz]; exact hu z hz)

end KS.Stability
