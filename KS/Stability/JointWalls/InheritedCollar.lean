import KS.Stability.JointWalls.StoppedCollar
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Each inherited physical layer supplies eight foot reaches on the
closed chart. Four are available to the ancestor test. The gap between
these two margins pays a fixed *laboratory* collar on any small-movement
cell, uniformly in the number and speed of the ancestors. -/
theorem joint_wall_inherited_collar {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (s T l w v e : ℝ)
    (sp : 0<s) (tp : 0≤T) (width : ∀ r∈Icc (0:ℝ) T,0<w+e*r)
    (left : |v| * T≤1) (right : |v+e| * T≤1)
    (size : ∀ i,1≤(j i).age ∧ 1≤((j i).L:ℝ))
    (time : ∀ i t,t∈Icc s (s+T) → t∈Icc (j i).a (j i).b)
    (core : ∀ i r,r∈Icc (0:ℝ) T →
      (j i).u+8*(j i).age*((j i).L:ℝ)≤l+v*r-(j i).speed*(s+r-(j i).epoch) ∧
      l+v*r+(w+e*r)-(j i).speed*(s+r-(j i).epoch)≤(j i).v-8*(j i).age*((j i).L:ℝ)) :
    ∀ a h,0<a → a<h → h<T → ∃ a₀ b₀ c₀ d₀ A B δ : ℝ,
      0<a₀ ∧ a₀≤b₀ ∧ (∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b) ∧
      (∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
        x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ))) ∧ A<a ∧ h<B ∧ 0<δ ∧
      MapsTo (ancestorReverseChart s T l w v e)
        (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀) := by
  apply joint_wall_stopped_collar j s T l w v e 1 sp tp zero_lt_one width left right time
  intro i r hr x hx
  obtain ⟨hl,hu⟩:=core i r hr
  have mag : 1≤(j i).age*((j i).L:ℝ):=one_le_mul_of_one_le_of_one_le (size i).1 (size i).2
  simp only [zero_mul,add_zero]
  exact ⟨by nlinarith only [hl,hx.1,mag],by nlinarith only [hu,hx.2,mag]⟩
end KS.Stability