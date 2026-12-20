import KS.Stability.Reverse.CanonicalConjugatedField
import KS.Stability.Reverse.PhysicalWeightedPair
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_canonical_weighted_mass {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) (t l w : ℝ) (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i x,x∈Icc l (l+w) →
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    let Y := fun x => Real.exp (∑ i,(j i).observe 0 0 x t)*((Real.sqrt w)⁻¹*jetRep z ((x-l)/w))
    MemLp Y 2 volume ∧ (∀ x,x∉Icc l (l+w) → Y x=0) ∧ ∀ F : ℝ → ℝ,
      (∫ x,F x*(Y x)^2)=roughCellPair (fun y => F (l+w*y)*Real.exp (2*∑ i,(j i).observe 0 0 (l+w*y) t)) p p := by
  intro Y
  obtain ⟨B,hB,D,Z,HZ⟩ := reverse_actual_weighted_zero_jet j H t l w ht hw htI hBuf
  let W := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
  have eql : W=Y := reverse_canonical_conjugated_field j (zero_trace_jet_C1 H) B HZ t l w hw hB
  have N : MemLp W 2 volume := (reverse_physical_zero_jet HZ l w hw).2.2.2.2.1
  rw [←eql]
  refine ⟨N,?_,?_⟩
  · intro x hx
    by_cases h : x≤l
    · rw [show W x=(Real.sqrt w)⁻¹*jetRep Z ((x-l)/w) from rfl,
        (HZ.outside _ (Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw.le))).1,mul_zero]
    · have ge : 1≤(x-l)/w := (le_div_iff₀ hw).2 (by
        have k := le_of_not_ge (fun hh => hx ⟨le_of_not_ge h,hh⟩)
        linarith)
      rw [show W x=(Real.sqrt w)⁻¹*jetRep Z ((x-l)/w) from rfl,(HZ.outside _ (Or.inr ge)).1,mul_zero]
  · intro F
    apply (reverse_physical_weighted_pair B p D Z HZ l w hw F).trans
    apply integral_congr_ae (μ := cellMeasure)
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with x hx
    rw [hB x (mem_Icc_of_Ioc hx)]
end KS.Stability
