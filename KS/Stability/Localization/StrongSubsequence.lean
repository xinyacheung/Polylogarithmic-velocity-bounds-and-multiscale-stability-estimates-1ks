import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Sequences
open Set Filter Metric
open scoped Topology
namespace KS.Stability
/-- Fixed-scale smooth approximations only need to approximate the tail.
No translation control at shifts below the physical radius is used. -/
theorem local_strong_subsequence_of_approximations
    {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℕ → X)
    (approx : ∀ ε : ℝ,0<ε → ∃ v : ℕ → X,TotallyBounded (range v) ∧
      ∀ᶠ n in atTop,dist (u n) (v n)<ε) :
    ∃ w : X,∃ sub : ℕ → ℕ,StrictMono sub ∧ Tendsto (u ∘ sub) atTop (𝓝 w) := by
  have tight : TotallyBounded (range u) := by
    refine Metric.totallyBounded_iff.mpr ?_
    intro ε hε
    obtain ⟨v,hv,near⟩ := approx (ε/2) (half_pos hε)
    obtain ⟨F,fin,net⟩ := Metric.totallyBounded_iff.mp hv (ε/2) (half_pos hε)
    obtain ⟨N,hN⟩ := eventually_atTop.1 near
    refine ⟨F ∪ u '' (Finset.range N : Set ℕ),fin.union ((Finset.range N).finite_toSet.image u),?_⟩
    rintro _ ⟨n,rfl⟩
    simp only [mem_iUnion]
    by_cases hn : N≤n
    · have cover := net (mem_range_self n)
      simp only [mem_iUnion,mem_ball] at cover
      obtain ⟨y,hy,dy⟩ := cover
      exact ⟨y,Or.inl hy,(dist_triangle _ (v n) _).trans_lt (by linarith only [hN n hn,dy])⟩
    · exact ⟨u n,Or.inr ⟨n,Finset.mem_range.mpr (lt_of_not_ge hn),rfl⟩,mem_ball_self hε⟩
  have compact : IsCompact (closure (range u)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨tight.closure,isClosed_closure.isComplete⟩
  obtain ⟨w,_,sub,mono,con⟩ := compact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨w,sub,mono,con⟩
end KS.Stability

