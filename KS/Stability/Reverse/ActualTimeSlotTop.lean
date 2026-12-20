import KS.Stability.Clamped.ReverseActualAncestorTimeEnergy
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_smooth_limit_top {μ : Measure ℝ} (f : ℕ → ℝ → C(ℝ,ℝ))
    (g : ℝ → ℝ → ℝ) (N : ℝ)
    (bound : ∀ n,∀ᵐ r ∂μ,∀ᵐ y ∂cellMeasure,|f n r y|≤N)
    (lim : ∀ᵐ r ∂μ,∀ᵐ y ∂cellMeasure,Tendsto (fun n => f n r y) atTop (𝓝 (g r y))) :
    ∀ᵐ r ∂μ,MemLp (g r) ∞ cellMeasure := by
  filter_upwards [ae_all_iff.mpr bound,lim] with r B L
  apply memLp_top_of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (f n r).continuous.aestronglyMeasurable) L) N
  filter_upwards [ae_all_iff.mpr B,L] with y H T
  apply le_of_tendsto T.norm
  exact Eventually.of_forall (fun n => H n)

theorem reverse_actual_time_slot_top
    {n : ℕ} {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (s left width v e : ℝ)
    (a₀ b₀ c₀ d₀ : ℝ) (ha₀ : 0<a₀) (hab₀ : a₀≤b₀)
    (htI : ∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (a h : ℝ) (_ha : 0≤a) (hah : a≤h) (_ht : h<T.val)
    (A B δ : ℝ) (hAa : A<a) (hhB : h<B) (hδ : 0<δ)
    (hMap : MapsTo (ancestorReverseChart s T.val left width v e)
      (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀)) :
    let q := actualAncestorReverseWeight j s T.val left width v e
    ∀ᵐ r ∂volume.restrict (Ioc a h),MemLp (fun y => planeT q (r,y)) ∞ cellMeasure := by
  intro q
  obtain ⟨N,⟨J⟩⟩ := actual_reverse_ancestor_collar_approximation j s T.val left width v e
    a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf hAa hah hhB hδ hMap
  exact reverse_smooth_limit_top (fun n r => J.w n r 0) _ N J.timeBound J.timeLimit

end KS.Stability
