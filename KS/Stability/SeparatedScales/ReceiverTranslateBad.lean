import KS.Stability.SeparatedScales.ReceiverWideUnion
open Set MeasureTheory
namespace KS.Stability

theorem separated_scale_receiver_translate_bad (s a b : ℝ) (E : Set ℝ) (hm : MeasurableSet E) :
    let τ:=fun t : ℝ=>-s+t
    MeasurableSet (τ ⁻¹' E) ∧ ((volume : Measure ℝ).restrict (Ioc (s+a) (s+b))).real (τ ⁻¹' E)
      = ((volume : Measure ℝ).restrict (Ioc a b)).real E := by
  intro τ
  have mp : MeasurePreserving τ volume volume:=measurePreserving_add_left (volume:Measure ℝ) (-s)
  have pre:=mp.measurable hm
  refine ⟨pre,?_⟩
  have eq : (τ ⁻¹' E) ∩ Ioc (s+a) (s+b) = τ ⁻¹' (E ∩ Ioc a b) := by
    ext x
    change (τ x∈E ∧ s+a<x ∧ x≤s+b) ↔ τ x∈E ∧ a< -s+x ∧ -s+x≤b
    constructor <;> rintro ⟨e,l,r⟩ <;> exact ⟨e,by linarith,by linarith⟩
  rw [measureReal_def,measureReal_def,Measure.restrict_apply pre,Measure.restrict_apply hm,eq,
    ←Measure.map_apply mp.measurable (hm.inter measurableSet_Ioc),mp.map_eq]

end KS.Stability
