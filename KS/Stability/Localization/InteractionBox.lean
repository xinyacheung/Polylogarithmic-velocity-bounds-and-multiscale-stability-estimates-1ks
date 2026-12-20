import KS.Stability.FiniteIntervals.HLBulkFluxBalance
open Set MeasureTheory Filter
namespace KS.Stability
/-- Exact finite-box version of an interaction split into its positive
quartic and the reduced signed remainder. Both actual time faces persist. -/
theorem local_interaction_box {a b l h : ℝ} (ab : a≤b) (lh : l≤h) (A G F Q R : ℝ→ℝ→ℝ)
    (cg : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc l h))
    (cq : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ Icc l h))
    (cr : ContinuousOn (Function.uncurry R) (Icc a b ×ˢ Icc l h))
    (ft : ∀ t∈Icc a b,∀ x∈Icc l h,HasDerivAt (fun z => A z x) (G t x+Q t x+R t x) t)
    (gx : ∀ t∈Icc a b,∀ x∈Icc l h,HasDerivAt (F t) (G t x) x)
    (edge : ∀ t∈Icc a b,F t h=F t l) :
    (∫ t in a..b,∫ x in l..h,Q t x)=(∫ x in l..h,A b x-A a x)-(∫ t in a..b,∫ x in l..h,R t x) := by
  let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
  have eq := finite_HL_bulk_flux_balance ab lh A F (fun t x => G t x+Q t x+R t x) G
    (fun t x => Q t x+R t x) ((cg.add cq).add cr) cg (cq.add cr) ft gx edge (fun _ _ _ _ => by ring)
  obtain ⟨IQ,_,_,PQ⟩ := finite_HL_rectangle_integrals ab lh Q cq
  obtain ⟨IR,_,_,PR⟩ := finite_HL_rectangle_integrals ab lh R cr
  have P := (finite_HL_rectangle_integrals ab lh (fun t x => Q t x+R t x) (cq.add cr)).2.2.2
  change Integrable (fun z : ℝ×ℝ => Q z.1 z.2) μ at IQ
  change Integrable (fun z : ℝ×ℝ => R z.1 z.2) μ at IR
  change (∫ z,Q z.1 z.2+R z.1 z.2 ∂μ)=_ at P
  rw [integral_add IQ IR,PQ,PR] at P
  linarith only [P,eq]
end KS.Stability