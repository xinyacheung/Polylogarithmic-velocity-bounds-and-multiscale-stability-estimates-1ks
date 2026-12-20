import KS.Stability.Clamped.UniformTests
open Set Filter Metric
open scoped Topology
namespace KS.Stability

/-- Uniform convergence for a dense class of fixed tests and a uniform
mass bound imply uniform convergence for every compact family of tests. -/
theorem uniform_compact_tests {I X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Filter I) (P : I → X → H) (W : X → H) (B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ i t,‖P i t‖ ≤ B) (hw : ∀ t,‖W t‖ ≤ B)
    (D : Set H) (hD : Dense D)
    (h : ∀ x ∈ D,∀ ε : ℝ,0 < ε → ∀ᶠ i in L,∀ t,|inner ℝ (P i t) x-inner ℝ (W t) x| < ε)
    (K : Set H) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in L,∀ t,∀ x ∈ K,|inner ℝ (P i t) x-inner ℝ (W t) x| < ε := by
  let δ := ε/(4*(B+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun q : D => ball q.val δ) (fun _ => isOpen_ball) (by
    intro x _
    obtain ⟨y,hy,hd⟩ := hD.exists_dist_lt x hδ
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hd⟩)
  have he : ∀ᶠ i in L,∀ q ∈ s,∀ t,|inner ℝ (P i t) q.val-inner ℝ (W t) q.val|<ε/2 :=
    (eventually_all_finite s.finite_toSet).mpr (fun q _ => h q.val q.property (ε/2) (by positivity))
  filter_upwards [he] with i hi
  intro t x hx
  obtain ⟨q,hq,hball⟩ := mem_iUnion₂.mp (hs hx)
  have hdist : ‖x-q.val‖ < δ := by simpa [mem_ball,dist_eq_norm] using hball
  have hb : B*‖x-q.val‖ < ε/4 := by
    have H := (lt_div_iff₀ (by positivity : 0 < 4*(B+1))).mp hdist
    nlinarith [norm_nonneg (x-q.val)]
  have hj (z : H) (hz : ‖z‖ ≤ B) : |inner ℝ z x-inner ℝ z q.val| < ε/4 := by
    rw [← inner_sub_right,← Real.norm_eq_abs]
    exact ((norm_inner_le_norm (𝕜 := ℝ) z _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))).trans_lt hb
  have h1 := hj (P i t) (hp i t); have h2 := hj (W t) (hw t)
  have h3 := hi q hq t
  have H := abs_sub_le (inner ℝ (P i t) x) (inner ℝ (P i t) q.val) (inner ℝ (W t) x)
  have H' := abs_sub_le (inner ℝ (P i t) q.val) (inner ℝ (W t) q.val) (inner ℝ (W t) x)
  rw [abs_sub_comm (inner ℝ (W t) q.val) (inner ℝ (W t) x)] at H'
  linarith only [H,H',h1,h2,h3]

end KS.Stability