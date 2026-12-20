import KS.Stability.DeepWings.ActualStrongCapture
import KS.Stability.FiniteIntervals.LocalEnvelopeLock
open Set Filter MeasureTheory
open scoped NNReal Topology
namespace KS.Stability

/-- Capture needs order and Lipschitz control only on the genuinely
protected window. The constant time extension is used solely to apply
the clipped limiting argument and agrees locally at a.e. physical time. -/
theorem actual_deep_wing_protected_capture
    {a b W A : ℝ} (ab : a≤b) (Ap : 0<A) (D : ℝ → ℝ) (K : ℝ≥0)
    (lip : LipschitzOnWith K D (Icc a b)) (order : ∀ t∈Icc a b,0≤D t)
    (init : D a<W) (size : D a≤A*(b-a))
    (active : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      0<D t → D t<W → deriv D t≤-A) : D b=0 := by
  let G := fun t => D (projIcc a b ab t)
  have eq (t : ℝ) (ht : t∈Icc a b) : G t=D t := by
    change D (projIcc a b ab t)=D t
    rw [projIcc_of_mem ab ht]
  have gl : LipschitzWith K G := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro u v
    have hp := (LipschitzWith.projIcc ab).dist_le_mul u v
    simp only [NNReal.coe_one,one_mul,Subtype.dist_eq] at hp
    exact (lip.dist_le_mul _ (projIcc a b ab u).property _ (projIcc a b ab v).property).trans
      (mul_le_mul_of_nonneg_left hp K.coe_nonneg)
  have fee : ∀ᵐ t ∂(volume.restrict (Ioc a b)),0<G t → G t<W → deriv G t≤-A := by
    rw [←restrict_Ioo_eq_restrict_Ioc] at active ⊢
    filter_upwards [active,ae_restrict_mem measurableSet_Ioo] with t act ht
    have same : G=ᶠ[𝓝 t] D := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact eq u (Ioo_subset_Icc_self hu)
    rw [eq t (Ioo_subset_Icc_self ht),same.deriv_eq]
    exact act
  rw [←eq b ⟨ab,le_rfl⟩]
  exact actual_deep_wing_strong_capture ab Ap G K gl (fun t => order _ (projIcc a b ab t).property)
    (by simpa only [eq a ⟨le_rfl,ab⟩] using init)
    (by simpa only [eq a ⟨le_rfl,ab⟩] using size) fee

end KS.Stability
