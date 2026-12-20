import KS.Stability.Reverse.PhysicalJetAC
import KS.Stability.Reverse.PhysicalAffineSection
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

private theorem zero_mem {p : CellL2} {f : ℝ → ℝ} (h : p =ᵐ[cellMeasure] f)
    (out : ∀ x,x≤0 ∨ 1≤x → f x=0) : MemLp f 2 volume := by
  apply (cell_zero_extend_memLp p).ae_eq
  have H := (ae_restrict_iff' measurableSet_Ioc).mp h
  filter_upwards [H] with x hx
  by_cases k : x∈Ioc (0:ℝ) 1
  · simpa only [cellZeroExtend,indicator_of_mem k] using hx k
  · rw [cellZeroExtend,indicator_of_notMem k]
    apply (out x _).symm
    by_cases h0 : x≤0
    · exact Or.inl h0
    · exact Or.inr (le_of_not_ge (fun h1 => k ⟨lt_of_not_ge h0,h1⟩))

/-- The clamped L² jet supplies all three Sobolev slots on the actual
physical wall with the square-root-of-width normalization. -/
theorem reverse_physical_zero_jet {p dp z : CellL2}
    (H : C1ZeroExtension p dp z) (l w : ℝ) (hw : 0<w) :
    let b := (Real.sqrt w)⁻¹
    let X := fun x : ℝ => (x-l)/w
    let Y := fun x : ℝ => b*jetRep z (X x)
    Differentiable ℝ Y ∧ (∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x) ∧
    (∀ a c,AbsolutelyContinuousOnInterval Y a c) ∧
    (∀ a c,AbsolutelyContinuousOnInterval (deriv Y) a c) ∧
    MemLp Y 2 volume ∧ MemLp (deriv Y) 2 volume ∧ MemLp (deriv (deriv Y)) 2 volume ∧
    (∀ x,deriv Y x=(b/w)*jetDRep z (X x)) ∧
    (∀ᵐ x ∂volume,deriv (deriv Y) x=((b/w)/w)*cellZeroExtend z (X x)) := by
  intro b X Y
  have DX (x : ℝ) : HasDerivAt X (1/w) x :=
    ((hasDerivAt_id x).sub_const l).div_const w
  have DY (x : ℝ) : HasDerivAt Y ((b/w)*jetDRep z (X x)) x := by
    convert (((H.derivative (X x)).comp x (DX x)).const_mul b) using 1 <;> first | rfl | ring
  have D : deriv Y=fun x => (b/w)*jetDRep z (X x) := funext (fun x => (DY x).deriv)
  have D2 : ∀ᵐ x ∂volume,HasDerivAt (deriv Y) (((b/w)/w)*cellZeroExtend z (X x)) x := by
    rw [D]
    filter_upwards [(reverse_affine_section_null l w hw).ae (jet_drep_AC z).2] with x h
    convert ((h.comp x (DX x)).const_mul (b/w)) using 1 <;> first | rfl | ring
  have mem := zero_mem H.valueRep (fun x hx => (H.outside x hx).1)
  have memD := zero_mem H.derivativeRep (fun x hx => (H.outside x hx).2)
  have I : Integrable (cellZeroExtend z) := by
    simpa only [cellOneC,ContinuousMap.coe_mk,mul_one] using cell_zero_extend_integrable_test z cellOneC
  refine ⟨fun x => (DY x).differentiableAt,D2.mono (fun _ h => h.differentiableAt),?_,?_,
    (reverse_affine_section_memLp mem l w hw).const_mul b,?_,?_,fun x => (DY x).deriv,D2.mono (fun _ h => h.deriv)⟩
  · have C : ContDiff ℝ 1 Y := contDiff_const.mul (H.regular.comp ((contDiff_id.sub contDiff_const).div_const w))
    exact fun a c => C.contDiffOn.absolutelyContinuousOnInterval
  · intro a c
    rw [D]
    rw [jet_drep_zero_primitive]
    exact (reverse_affine_primitive_AC I l w hw a c).const_mul (b/w)
  · rw [D]
    exact (reverse_affine_section_memLp memD l w hw).const_mul (b/w)
  · apply ((reverse_affine_section_memLp (cell_zero_extend_memLp z) l w hw).const_mul ((b/w)/w)).ae_eq
    exact D2.mono (fun _ h => h.deriv.symm)
end KS.Stability
