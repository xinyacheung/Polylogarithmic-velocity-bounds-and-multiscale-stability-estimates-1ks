import KS.Stability.Clamped.ReverseMovingMotherPhysical
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- A common physical clock for every coefficient and all three actual
reverse spatial slots. Applicable to either Davies sign and its squared sum. -/
theorem joint_wall_chronological_return {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {g : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (H : TimeInterval T → CellL2 → CellL2 → CellL2 → ℝ) :
    let θ := projIcc 0 T.val T.property
    let Z := timeReflection T.val (timeExtend W.ageCurvature)
    let age := fun r => H (timeReverse T (θ r)) (W.agePath (θ r)) (cellVolterra (W.ageCurvature r)) (W.ageCurvature r)
    let phy := fun r => H (θ r) (W.physicalPath (θ r)) (cellVolterra (Z r)) (Z r)
    IntervalIntegrable age volume 0 T.val →
      Integrable phy (timeMeasure T) ∧ (∫ r,phy r ∂timeMeasure T)=∫ r in 0..T.val,age r := by
  intro θ Z age phy int
  have ht := time_slab_reflect_ae (time_extend_restrict W.ageCurvature)
  have hz := ae_restrict_of_ae (μ:=volume) (s:=Ioc (0:ℝ) T.val) (time_reflection_ae T.val (timeExtend W.ageCurvature))
  have eq : phy=ᵐ[timeMeasure T] fun r => age (T.val-r) := by
    filter_upwards [ht,hz,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=T.val))] with r htr hzr hr
    have hi := mem_Icc_of_Ioc hr
    have hp := physical_reverse_age_slice W r hi
    have hc := reverse_clip_clock r hi
    change θ (T.val-r)=timeReverse T (θ r) at hc
    change W.physicalPath (θ r)=W.agePath (θ (T.val-r)) at hp
    change Z r=timeExtend W.ageCurvature (T.val-r) at hzr
    rw [htr] at hzr
    dsimp only [phy,age]
    rw [hzr,hp,hc,reverse_clock_involution (T:=T) (θ r)]
  have rev := int.comp_sub_left T.val
  simp only [sub_zero,sub_self] at rev
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).1 rev.symm).congr eq.symm,?_⟩
  rw [integral_congr_ae eq]
  change (∫ r in Ioc (0:ℝ) T.val,age (T.val-r))=_
  rw [←intervalIntegral.integral_of_le T.property]
  simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left (f:=age) (a:=(0:ℝ)) (b:=T.val) T.val
end KS.Stability