import KS.Stability.Reverse.JointLocalMarkerSticking
import Mathlib.Data.Int.Interval
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- An independently constructed coarse-lattice marker is precisely the
original fixed trajectory with the coarse multiple as its bottom label.
Both paths use the same physical height and the same finite envelope. -/
theorem actual_deep_wing_same_coarse_trajectory
    (H : ℝ→ℝ→ℝ) (Z C : ℤ→ℝ→ℝ)
    {a b h T L R o step : ℝ} (m : ℕ) (hp : 0<h)
    (hc : ∀ t∈Icc 0 T,ContinuousOn (H t) (Icc a b))
    (hf : ∀ i : ℤ,o+(i:ℝ)*step∈Icc L R →
      Z i 0=o+(i:ℝ)*step ∧ AbsolutelyContinuousOnInterval (Z i) 0 T ∧
        actualFiniteMarkerVelocity H a b h T (Z i))
    (hg : ∀ i : ℤ,o+(i:ℝ)*((m:ℝ)*step)∈Icc L R →
      C i 0=o+(i:ℝ)*((m:ℝ)*step) ∧ AbsolutelyContinuousOnInterval (C i) 0 T ∧
        actualFiniteMarkerVelocity H a b h T (C i)) :
    ∀ i : ℤ,o+(i:ℝ)*((m:ℝ)*step)∈Icc L R → ∀ t∈Icc 0 T,
      C i t=Z (i*(m:ℤ)) t := by
  intro i hi t ht
  have E : o+((i*(m:ℤ):ℤ):ℝ)*step=o+(i:ℝ)*((m:ℝ)*step) := by
    push_cast
    ring
  obtain ⟨f,fa,fv⟩ := hf (i*(m:ℤ)) (E.symm ▸ hi)
  obtain ⟨g,ga,gv⟩ := hg i hi
  exact (reverse_joint_local_marker_sticking H (Z (i*(m:ℤ))) (C i) hp le_rfl ht.1 ht.2
    hc fa ga fv gv).2 ((g.trans E.symm).trans f.symm)

/-- Exactly the active labels of the coarse lattice, seen in the fixed
fine grid. This also transfers a physical no-neighbor condition. -/
theorem actual_deep_wing_coarse_lattice_labels (m : ℕ) (_mp : 0<m)
    {o step L R : ℝ} (k : ℤ) (hk : k%(m:ℤ)=0) (room : o+(k:ℝ)*step∈Icc L R) :
    ∃ i : ℤ,k=i*(m:ℤ) ∧ o+(i:ℝ)*((m:ℝ)*step)∈Icc L R := by
  have h := Int.emod_add_ediv_mul k (m:ℤ)
  let i := k/(m:ℤ)
  have he : k=i*(m:ℤ) := by rw [hk,zero_add] at h; exact h.symm
  have e : o+(k:ℝ)*step=o+(i:ℝ)*((m:ℝ)*step) := by rw [he];push_cast;ring
  exact ⟨i,he,e ▸ room⟩

end KS.Stability
