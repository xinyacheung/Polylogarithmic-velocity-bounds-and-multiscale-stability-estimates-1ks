import KS.Stability.Estimates.SmoothPlaneTestJets
import KS.Stability.Estimates.SmoothApproximationSlots
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Only three directional differentiations are needed: q to q_y,
q_y to q_yy, and q to q_t. No time derivative of q_y or of q_yy
is imposed on the limiting field. -/
structure PlaneTestAxis (f g : TestPlane → ℝ) (v : TestPlane) where
  K : ℝ≥0
  lipschitz : ∀ z,LipschitzWith K (fun t : ℝ => f (z+t • v))
  differential : ∀ᵐ z ∂volume,HasDerivAt (fun t : ℝ => f (z+t • v)) (g z) 0
theorem smoothed_axis_identity (n : ℕ) {f g : TestPlane → ℝ} {v : TestPlane}
    (h : PlaneTestAxis f g v) (hf : Measurable f) (hg : Measurable g)
    (hi : LocallyIntegrable f volume) (M : ℝ) (hb : ∀ z,|f z|≤M) :
    planeDir v (smoothTestSlot n f)=smoothTestSlot n g := by
  funext z
  have H := smooth_test_slot_derivative n f g hf hg M hb v h.K h.lipschitz h.differential z
  have hline : HasDerivAt (fun t : ℝ => z+t • v) v 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have hd := (smooth_test_slot_contDiff n f hi).differentiable (by simp)
  have hc := (hd (z+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hline
  simpa only [planeDir,zero_smul,add_zero] using hc.unique H
theorem smooth_approximate_four_slots (g : Fin 3 → TestPlane → ℝ) (gt : TestPlane → ℝ)
    (h : ∀ i,Measurable (g i)) (ht : Measurable gt) (hi : ∀ i,LocallyIntegrable (g i) volume)
    (M : ℝ) (hb : ∀ i z,|g i z|≤M)
    (d₀ : PlaneTestAxis (g 0) (g 1) (0,1))
    (d₁ : PlaneTestAxis (g 1) (g 2) (0,1))
    (dt : PlaneTestAxis (g 0) gt (1,0)) (n : ℕ) :
    ∃ j w : ℝ → Fin 3 → C(ℝ,ℝ),
    (∀ t y i,j t i y=smoothTestSlot n (g i) (t,y)) ∧ (∀ t y,w t 0 y=smoothTestSlot n gt (t,y)) ∧
    (∀ i,Continuous (fun z : ℝ × Icc (0:ℝ) 1 => w z.1 i z.2.val)) ∧
    (∀ t y i,HasDerivAt (fun r => j r i y) (w t i y) t) ∧
    ∀ t,∀ p∈({j t,w t} : Set (Fin 3 → C(ℝ,ℝ))),
      (∀ y,HasDerivAt (p 0) (p 1 y) y) ∧ (∀ y,HasDerivAt (p 1) (p 2 y) y) := by
  obtain ⟨j,w,E,C,T,S⟩ := smooth_plane_test_jets (smoothTestSlot n (g 0)) (smooth_test_slot_contDiff n _ (hi 0))
  have D₀ := smoothed_axis_identity n d₀ (h 0) (h 1) (hi 0) M (hb 0)
  have D₁ := smoothed_axis_identity n d₁ (h 1) (h 2) (hi 1) M (hb 1)
  have Dt := smoothed_axis_identity n dt (h 0) ht (hi 0) M (hb 0)
  refine ⟨j,w,?_,fun t y => (E t y).2.2.2.trans (congrFun Dt (t,y)),C,T,S⟩
  intro t y i
  fin_cases i
  · exact (E t y).1
  · exact (E t y).2.1.trans (congrFun D₀ (t,y))
  · change j t 2 y=smoothTestSlot n (g 2) (t,y)
    simpa only [D₀,D₁] using (E t y).2.2.1
end KS.Stability