import KS.Stability.Clamped.ReverseActualAncestorProtection
import KS.Stability.Clamped.ReverseAncestorAffineCollar
import KS.Stability.FiniteIntervals.ActualProtectedFootConsumer
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Actual interior protected domains, histories, and the two linear
source values. This record contains only space-time geometry and KS data. -/
def JointWallStoppedProtection {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cert : ∀ i,ObservedAncestorProtection (j i))
    (s Tv left width v e obs V k E₀ : ℝ) : Prop :=
    let time := fun r : ℝ => s+Tv-r
    let x₀ := fun r : ℝ => left+v*(Tv-r)
    let w := fun r : ℝ => width+e*(Tv-r)
    (∀ a h,0<a → a<h → h<Tv → ∃ a₀ b₀ c₀ d₀ A B δ : ℝ,
      0<a₀ ∧ a₀≤b₀ ∧ (∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b) ∧
      (∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
        x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ))) ∧ A<a ∧ h<B ∧ 0<δ ∧
      MapsTo (ancestorReverseChart s Tv left width v e)
        (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀)) ∧
    (∀ r∈Ioo (0:ℝ) Tv,∀ y∈Ioo (0:ℝ) 1,∀ i,
      ancestorReverseChart s Tv left width v e (r,y)∈(cert i).domain 0 0) ∧
    (∀ r∈Ioo (0:ℝ) Tv,∀ x∈Ioo (x₀ r) (x₀ r+w r),
      (∃ p₀,ProtectedActualFootPast φ hφ p₀ (time r) x V) ∧
      |physicalKSHeightSlope φ hφ (time r) x-obs|≤k^3 ∧ ∀ i,
        let z := x-(j i).speed*(time r-(j i).epoch)
        |physicalKSHeightLinearTerm φ hφ (time r) ((j i).finiteLeft (time r) z+(j i).speed*(time r-(j i).epoch))|≤E₀ ∧
        |physicalKSHeightLinearTerm φ hφ (time r) ((j i).finiteRight (time r) z+(j i).speed*(time r-(j i).epoch))|≤E₀)
end KS.Stability
