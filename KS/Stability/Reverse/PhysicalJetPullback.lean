import KS.Stability.Reverse.PhysicalZeroJet
import KS.Stability.JointWalls.WallSpatialIsometry
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem reverse_physical_integral_from_cell (l w k : ℝ) (hw : 0<w) (F S : ℝ → ℝ)
    (out : ∀ᵐ x ∂volume,x∉Ioc l (l+w) → F x=0)
    (inside : ∀ᵐ y ∂cellMeasure,F (l+w*y)=k*S y) :
    (∫ x,F x)=w*k*(∫ y,S y ∂cellMeasure) := by
  have E : F=ᵐ[volume] (Ioc l (l+w)).indicator F := by
    filter_upwards [out] with x hx
    by_cases h : x∈Ioc l (l+w)
    · simp [h]
    · simp [h,hx h]
  rw [integral_congr_ae E,integral_indicator measurableSet_Ioc,
    ←intervalIntegral.integral_of_le (le_add_of_nonneg_right hw.le)]
  have C := wall_integral_change l w hw (fun y => F (l+w*y))
  have id (x : ℝ) : l+w*((x-l)/w)=x := by field_simp; ring
  simp only [id,intervalIntegral.integral_of_le zero_le_one] at C
  rw [C]
  have J := integral_congr_ae inside
  rw [integral_const_mul] at J
  change w*(∫ y,F (l+w*y) ∂cellMeasure)=_
  rw [J]
  ring

theorem reverse_physical_zerojet_pullback {p dp z : CellL2}
    (H : C1ZeroExtension p dp z) (l w : ℝ) (hw : 0<w) :
    let b := (Real.sqrt w)⁻¹
    let Y := fun x : ℝ => b*jetRep z ((x-l)/w)
    (∀ᵐ y ∂cellMeasure,Y (l+w*y)=b*p y ∧ deriv Y (l+w*y)=(b/w)*dp y ∧
      deriv (deriv Y) (l+w*y)=((b/w)/w)*z y) ∧
    ∀ᵐ x ∂volume,x∉Ioc l (l+w) → Y x=0 ∧ deriv Y x=0 ∧ deriv (deriv Y) x=0 := by
  intro b Y
  obtain ⟨_,_,_,_,_,_,_,D,D2⟩ := reverse_physical_zero_jet H l w hw
  change ∀ᵐ x ∂volume,deriv (deriv Y) x=((b/w)/w)*cellZeroExtend z ((x-l)/w) at D2
  have mp : QuasiMeasurePreserving (fun y : ℝ => l+w*y) volume volume :=
    (measurePreserving_add_left (volume:Measure ℝ) l).quasiMeasurePreserving.comp
      ((volume:Measure ℝ).quasiMeasurePreserving_smul hw.ne')
  have inv (y : ℝ) : (l+w*y-l)/w=y := by field_simp; ring
  constructor
  · filter_upwards [ae_restrict_of_ae (s := Ioc (0:ℝ) 1) (mp.ae D2),
      H.valueRep,H.derivativeRep,ae_restrict_mem measurableSet_Ioc] with y H2 pv dv hy
    refine ⟨?_,?_,?_⟩
    · change b*jetRep z ((l+w*y-l)/w)=_
      rw [inv,←pv]
    · rw [D]
      change (b/w)*jetDRep z ((l+w*y-l)/w)=_
      rw [inv,←dv]
    · rw [H2,inv,cellZeroExtend,indicator_of_mem hy]
  · filter_upwards [D2] with x hx
    intro hn
    have h : (x-l)/w∉Ioc (0:ℝ) 1 := by
      intro i
      exact hn ⟨sub_pos.mp ((div_pos_iff_of_pos_right hw).mp i.1),by linarith [(div_le_iff₀ hw).mp i.2]⟩
    have h0 : (x-l)/w≤0 ∨ 1≤(x-l)/w := by
      by_cases hy : (x-l)/w≤0
      · exact Or.inl hy
      · exact Or.inr (le_of_not_ge (fun h1 => h ⟨lt_of_not_ge hy,h1⟩))
    obtain ⟨a,d⟩ := H.outside _ h0
    exact ⟨by dsimp only [Y];rw [a,mul_zero],by rw [D,d,mul_zero],by rw [hx,cellZeroExtend,indicator_of_notMem h,mul_zero]⟩
end KS.Stability
