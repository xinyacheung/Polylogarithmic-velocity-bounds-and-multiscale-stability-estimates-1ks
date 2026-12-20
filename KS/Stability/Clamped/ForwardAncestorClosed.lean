import KS.Stability.Clamped.ForwardAncestorGraphData
import KS.Stability.Clamped.ForwardGraphClosed
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- At the two actual traces preserve all three weighted raw-jet slots.
Only the open-interval physical form estimate is required here. -/
theorem actual_forward_ancestor_closed_of_interior
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    {n : ℕ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (left width k Γ : ℝ)
    (hΓ : 0≤Γ) :
    let θ := projIcc 0 T.val T.property
    let B := fun z => -actualAncestorForwardPotential j s left width v e z
    let q := fun r y => Real.exp (2*B ((θ r).val,y))
    let P := fun r => W.path (θ r)
    let w := fun r => d (θ r)
    let E := fun r => roughCellPair (q r) (P r) (P r)
    let D := fun r => (k^4*E r+(w r)⁻¹^2*roughCellPair (q r) (cellVolterra (W.curvature r)) (cellVolterra (W.curvature r))+
        (w r)⁻¹^4*roughCellPair (q r) (W.curvature r) (W.curvature r))/16
    (∀ a h,0<a → a<h → h<T.val → ∃ F : ℝ → ℝ, IntervalIntegrable F volume a h ∧
        E h-E a=(∫ r in a..h,F r) ∧
        ∀ᵐ r ∂volume.restrict (Ioc a h),F r+D r≤(Γ*k^4)*E r) →
    ∀ b∈Icc 0 T.val,E b+(∫ r in 0..b,D r)≤E 0*Real.exp ((Γ*k^4)*b) := by
  intro θ B q P w E D law
  obtain ⟨tr,iE,iD,pos,cont⟩ := actual_forward_ancestor_graph_time_data W hs hd j left width k
  refine actual_forward_graph_closed E D T.val (Γ*k^4) T.property
    (mul_nonneg hΓ (by positivity)) tr iE iD pos cont ?_
  intro a h ha hah ht
  obtain ⟨F,iF,ends,cost⟩ := law a h ha hah ht
  have sub : uIcc a h ⊆ uIcc 0 T.val := by
    rw [uIcc_of_le hah.le,uIcc_of_le T.property]
    exact Icc_subset_Icc ha.le ht.le
  have ie : IntervalIntegrable E volume a h := iE.mono_set sub
  have id : IntervalIntegrable D volume a h := iD.mono_set sub
  rw [ends,←intervalIntegral.integral_add iF id,←intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hah.le,intervalIntegral.integral_of_le hah.le]
  exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hah.le).mp (iF.add id))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hah.le).mp (ie.const_mul (Γ*k^4))) cost

end KS.Stability
