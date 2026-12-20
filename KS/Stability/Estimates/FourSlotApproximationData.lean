import KS.Stability.Estimates.SmoothApproximateFourSlots
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
structure FourSlotApproximation (a b M : ℝ) (g : Fin 3 → TestPlane → ℝ) (gt : TestPlane → ℝ) where
  j : ℕ → ℝ → Fin 3 → C(ℝ,ℝ)
  w : ℕ → ℝ → Fin 3 → C(ℝ,ℝ)
  continuous : ∀ n i,Continuous (fun z : ℝ × Icc (0:ℝ) 1 => w n z.1 i z.2.val)
  time : ∀ n t y i,HasDerivAt (fun r => j n r i y) (w n t i y) t
  space : ∀ n t,t∈Icc a b → ∀ p∈({j n t,w n t} : Set (Fin 3 → C(ℝ,ℝ))),
    (∀ y,HasDerivAt (p 0) (p 1 y) y) ∧ (∀ y,HasDerivAt (p 1) (p 2 y) y)
  bound : ∀ n i,∀ᵐ r ∂volume.restrict (Ioc a b),∀ᵐ y ∂cellMeasure,|j n r i y|≤M
  timeBound : ∀ n,∀ᵐ r ∂volume.restrict (Ioc a b),∀ᵐ y ∂cellMeasure,|w n r 0 y|≤M
  limit : ∀ i,∀ᵐ r ∂volume.restrict (Ioc a b),∀ᵐ y ∂cellMeasure,Tendsto (fun n => j n r i y) atTop (𝓝 (g i (r,y)))
  timeLimit : ∀ᵐ r ∂volume.restrict (Ioc a b),∀ᵐ y ∂cellMeasure,Tendsto (fun n => w n r 0 y) atTop (𝓝 (gt (r,y)))
  ends : ∀ r∈({a,b} : Set ℝ),(∀ n,∀ᵐ y ∂cellMeasure,|j n r 0 y|≤M) ∧
    (∀ᵐ y ∂cellMeasure,Tendsto (fun n => j n r 0 y) atTop (𝓝 (g 0 (r,y))))
private theorem compact_loc_integrable {f : TestPlane → ℝ} (h : Measurable f) {M : ℝ} (hb : ∀ z,|f z|≤M) :
    LocallyIntegrable f volume :=
  (locallyIntegrable_const M).mono h.aestronglyMeasurable (Eventually.of_forall (fun z => (hb z).trans (le_abs_self M)))
theorem four_slot_approximation_exists (a b M : ℝ) (g : Fin 3 → TestPlane → ℝ) (gt : TestPlane → ℝ)
    (h : ∀ i,Measurable (g i)) (ht : Measurable gt) (hc : Continuous (g 0))
    (hb : ∀ i z,|g i z|≤M) (hbt : ∀ z,|gt z|≤M)
    (d₀ : PlaneTestAxis (g 0) (g 1) (0,1))
    (d₁ : PlaneTestAxis (g 1) (g 2) (0,1))
    (dt : PlaneTestAxis (g 0) gt (1,0)) : Nonempty (FourSlotApproximation a b M g gt) := by
  have hi (i : Fin 3) := compact_loc_integrable (h i) (hb i)
  choose j w ej ew cw tw sw using smooth_approximate_four_slots g gt h ht hi M hb d₀ d₁ dt
  have B (n : ℕ) (r y : ℝ) (i : Fin 3) : |j n r i y|≤M := by
    rw [ej]; exact smooth_test_slot_bound n _ M (Eventually.of_forall (hb i)) _
  have B' (n : ℕ) (r y : ℝ) : |w n r 0 y|≤M := by
    rw [ew]; exact smooth_test_slot_bound n _ M (Eventually.of_forall hbt) _
  have lim (f : TestPlane → ℝ) (hi : LocallyIntegrable f volume) :
      ∀ᵐ r ∂volume.restrict (Ioc a b),∀ᵐ y ∂cellMeasure,Tendsto (fun n => smoothTestSlot n f (r,y)) atTop (𝓝 (f (r,y))) := by
    apply ae_restrict_of_ae
    filter_upwards [smooth_test_slot_ae f hi] with r hr
    exact ae_restrict_of_ae hr
  refine ⟨⟨j,w,cw,tw,fun n t _ => sw n t,
    fun n i => Eventually.of_forall fun r => Eventually.of_forall fun y => B n r y i,
    fun n => Eventually.of_forall fun r => Eventually.of_forall fun y => B' n r y,?_,?_,?_⟩⟩
  · intro i
    simpa only [ej] using lim (g i) (hi i)
  · simpa only [ew] using lim gt (compact_loc_integrable ht hbt)
  · intro r hr
    refine ⟨fun n => Eventually.of_forall fun y => B n r y 0,Eventually.of_forall fun y => ?_⟩
    simpa only [ej] using smooth_test_slot_endpoint (g 0) hc (r,y)
end KS.Stability