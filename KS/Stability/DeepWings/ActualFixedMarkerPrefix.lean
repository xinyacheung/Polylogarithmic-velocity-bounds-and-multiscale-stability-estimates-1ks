import KS.Stability.Reverse.JointLocalParentGrid

open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- All terminal prefixes retain the same physical marker family,
initial lattice, and finite-action velocity feet. -/
theorem actual_deep_wing_fixed_marker_prefix (H : ℝ→ℝ→ℝ)
    (a b h L R o step M : ℝ) (Z : ℤ→ℝ→ℝ) {T t : ℝ}
    (tp : 0≤t) (ht : t≤T)
    (grid : ∀ i : ℤ,o+i*step∈Icc L R →
      Z i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Z i) 0 T ∧
      (∀ s∈Icc 0 T,∀ q∈Icc 0 T,|Z i s-Z i q|≤M*|s-q|) ∧
      actualFiniteMarkerVelocity H a b h T (Z i)) :
    ∀ i : ℤ,o+i*step∈Icc L R →
      Z i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Z i) 0 t ∧
      (∀ s∈Icc 0 t,∀ q∈Icc 0 t,|Z i s-Z i q|≤M*|s-q|) ∧
      actualFiniteMarkerVelocity H a b h t (Z i) := by
  intro i hi
  obtain ⟨init,ac,lip,vel⟩:=grid i hi
  have room : Icc 0 t⊆Icc 0 T := Icc_subset_Icc le_rfl ht
  have sub : uIcc 0 t⊆uIcc 0 T := by
    simpa only [uIcc_of_le tp,uIcc_of_le (tp.trans ht)] using room
  have ac' : AbsolutelyContinuousOnInterval (Z i) 0 t := ac.mono sub
  have new : actualFiniteMarkerVelocity H a b h t (Z i) :=
    vel.mono (fun _ hp hmem=>hp (room hmem))
  exact ⟨init,ac',fun s hs q hq=>lip s (room hs) q (room hq),new⟩

end KS.Stability
