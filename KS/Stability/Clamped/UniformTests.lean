import KS.Stability.Clamped.Approximation
open Set Filter Metric
open scoped Topology
namespace KS.Stability

/-- Eventual equi-Lipschitz control is enough: a fixed test only enters
the directed Galerkin system after its own finite stage. -/
theorem uniform_test_limit {ι X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (L : Filter ι) [L.NeBot] (F : ι → X → ℝ) (G : X → ℝ)
    (h : ∀ t,Tendsto (fun i => F i t) L (𝓝 (G t))) (K : ℝ) (hK : 0 ≤ K)
    (hLip : ∀ᶠ i in L,∀ t u, |F i t-F i u| ≤ K*dist t u) :
    (∀ t u, |G t-G u| ≤ K*dist t u) ∧
    ∀ ε : ℝ,0 < ε → ∀ᶠ i in L,∀ t,|F i t-G t| < ε := by
  have H (t u : X) : |G t-G u| ≤ K*dist t u :=
    le_of_tendsto ((h t).sub (h u)).abs (hLip.mono fun i hi => hi t u)
  refine ⟨H,?_⟩
  intro ε hε
  let δ := ε/(4*(K+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s,_,hs,cover⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) hδ
  have hf : ∀ᶠ i in L,∀ x ∈ s,|F i x-G x| < ε/2 :=
    (eventually_all_finite hs).mpr (fun x _ => by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (h x) (ε/2) (by positivity)))
  filter_upwards [hLip,hf] with i hi hnet
  intro t
  obtain ⟨x,hx,hb⟩ := Set.mem_iUnion₂.mp (cover (mem_univ t))
  have hdr : dist t x < δ := hb
  have hc : K*dist t x < ε/4 := by
    have H' := (lt_div_iff₀ (by positivity : 0 < 4*(K+1))).mp hdr
    nlinarith [dist_nonneg (x := t) (y := x)]
  calc
    |F i t-G t| ≤ |F i t-F i x|+|F i x-G x|+|G x-G t| := by
      exact (abs_sub_le (F i t) (G x) (G t)).trans (by linarith only [abs_sub_le (F i t) (F i x) (G x)])
    _ < ε := by have H' := H x t; rw [dist_comm x t] at H'; linarith only [hi t x,hnet x hx,H',hc]

end KS.Stability