import KS.Stability.Reverse.PhysicalJetPrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem jet_drep_zero_primitive (z : CellL2) :
    (jetDRep z : ℝ → ℝ) = fun x => ∫ y in (0:ℝ)..x,cellZeroExtend z y := by
  funext x
  change volterraContinuous z (clipToInterval x)=_
  rw [volterra_continuous_integral]
  by_cases hx : x≤0
  · have clip : (clipToInterval x).val=0 := by simp [clipToInterval,projIcc,hx]
    rw [clip,intervalIntegral.integral_same,intervalIntegral.integral_symm,
      intervalIntegral.integral_of_le hx]
    have h : (Ioc x 0 ∩ Ioc (0:ℝ) 1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun _ h => (not_lt_of_ge h.1.2) h.2.1
    unfold cellZeroExtend
    rw [setIntegral_indicator measurableSet_Ioc,h]
    simp
  by_cases hu : x≤1
  · have hx' : x∈Icc (0:ℝ) 1 := ⟨le_of_not_ge hx,hu⟩
    rw [show (clipToInterval x).val=x from congrArg Subtype.val (projIcc_of_mem zero_le_one hx'),
      intervalIntegral.integral_of_le hx'.1,intervalIntegral.integral_of_le hx'.1]
    unfold cellZeroExtend
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc le_rfl hu)]
  · have hi : 1≤x := le_of_not_ge hu
    have clip : (clipToInterval x).val=1 := by simp [clipToInterval,projIcc,hi]
    rw [clip,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le (zero_le_one.trans hi)]
    unfold cellZeroExtend
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (Ioc_subset_Ioc le_rfl hi)]

theorem jet_drep_AC (z : CellL2) :
    (∀ a b,AbsolutelyContinuousOnInterval (jetDRep z : ℝ → ℝ) a b) ∧
    ∀ᵐ x ∂volume,HasDerivAt (jetDRep z) (cellZeroExtend z x) x := by
  have I : Integrable (cellZeroExtend z) := by
    simpa only [cellOneC,ContinuousMap.coe_mk,mul_one] using cell_zero_extend_integrable_test z cellOneC
  rw [jet_drep_zero_primitive]
  refine ⟨?_,(_root_.LocallyIntegrable.ae_hasDerivAt_integral I.locallyIntegrable).mono (fun x H => H 0)⟩
  intro a b
  have J := (I.intervalIntegrable (a := a) (b := b)).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have H : ContDiff ℝ 1 (fun _ : ℝ => ∫ y in (0:ℝ)..a,cellZeroExtend z y) := contDiff_const
  have add := H.contDiffOn.absolutelyContinuousOnInterval.add J
  convert add using 1
  funext x
  exact (intervalIntegral.integral_add_adjacent_intervals I.intervalIntegrable I.intervalIntegrable).symm
end KS.Stability
