import KS.Stability.JointWalls.TiltedAncestorTest
import KS.Stability.Reverse.ActualTimeSlotTop
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem joint_wall_tilted_time_slot_top
    {n : ℕ} {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (s left width v e o u β : ℝ)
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
    let q := fun z => Real.exp (2*jointAncestorDaviesPotential j s T.val left width v e o u β z)
    ∀ᵐ r ∂volume.restrict (Ioc a h),MemLp (fun y => planeT q (r,y)) ⊤ cellMeasure := by
  intro q
  obtain ⟨N,⟨J⟩⟩ := joint_wall_tilted_ancestor_test j s T.val left width v e o u β
    a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf hAa hah hhB hδ hMap
  exact reverse_smooth_limit_top (fun n r => J.w n r 0) _ N J.timeBound J.timeLimit

end KS.Stability
