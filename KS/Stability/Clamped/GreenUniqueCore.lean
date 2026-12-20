import KS.Stability.Clamped.GreenGenerator
import KS.Stability.Clamped.GreenTrace
import KS.Stability.Clamped.ZeroEnergy
import KS.Stability.Clamped.ResolventInjective
open Set MeasureTheory
open scoped NNReal InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem green_zero_trace_of_dissipation (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) (w : TimeInterval T → CellL2)
    (k : ℝ) (hK : ∀ t x, 2*inner ℝ x ((ContinuousLinearMap.adjoint (greenGenerator d hd b c t)) x) ≤ k*inner ℝ x (cellResolvent x))
    (h : GreenTrace (greenGenerator d hd b c) w 0) : ∀ t,w t=0 := by
  let A := greenGenerator d hd b c
  let θ := projIcc 0 T.val T.property
  let u := fun r => w (θ r)
  let F := greenForce A w
  obtain ⟨B,hB,hb⟩ := h.bounded
  have hn : 0 ≤ ‖A‖ := ((A ⟨0,le_rfl,T.property⟩).opNorm_nonneg).trans (A.norm_coe_le_norm _)
  have bound (r : ℝ) : ‖F r‖ ≤ ‖A‖*B := by
    change ‖(ContinuousLinearMap.adjoint (A (θ r))) (u r)‖ ≤ _
    exact ((ContinuousLinearMap.adjoint (A (θ r))).le_opNorm _).trans
      (mul_le_mul (by simpa using A.norm_coe_le_norm (θ r)) (hb _) (norm_nonneg _) hn)

  have hu : u 0=0 := by
    change w (projIcc 0 T.val T.property 0)=0
    rw [projIcc_of_mem T.property (show (0:ℝ) ∈ Icc 0 T.val from ⟨le_rfl,T.property⟩)]
    exact h.initial
  have eqn (r : ℝ) (hr : r ∈ Icc 0 T.val) : cellResolvent (u r)=∫ z in (0:ℝ)..r,F z := by
    have H := h.equation ⟨r,hr⟩
    change cellResolvent (w (projIcc 0 T.val T.property r))=_
    rw [projIcc_of_mem T.property hr]
    rw [map_zero,sub_zero] at H
    exact H
  have H := elliptic_zero_energy cellResolvent resolvent_symmetric u F B (‖A‖*B) k T.val
    hB (mul_nonneg hn hB) T.property (fun r => hb (θ r)) bound
    (fun q => (h.weakContinuous q).comp continuous_projIcc) h.integrable hu eqn (fun r _ => hK (θ r) (u r))
  intro t
  have ht := H t.val t.property
  change inner ℝ (w (projIcc 0 T.val T.property t.val)) (cellResolvent (w (projIcc 0 T.val T.property t.val))) ≤ 0 at ht
  rw [projIcc_of_mem T.property t.property] at ht
  change inner ℝ (w t) (cellResolvent (w t)) ≤ 0 at ht
  have hE := resolvent_energy (w t) (w t)
  rw [real_inner_self_eq_norm_sq,real_inner_comm (w t)] at hE
  have hz : ‖cellResolventD2 (w t)‖=0 := by exact sq_eq_zero_iff.mp (le_antisymm (hE.le.trans ht) (sq_nonneg _))
  obtain ⟨h0,h1,_⟩ := resolvent_jets (w t)
  apply resolvent_injective
  exact norm_eq_zero.mp (le_antisymm ((h0.trans h1).trans hz.le) (norm_nonneg _))

end KS.Stability
