import KS.Stability.Localization.InteractionReduced
open Set
namespace KS.Stability
/-- Only the actual jets up to order two enter the continuous reduced bulk. -/
theorem local_interaction_remainder_cont {X : Type*} [TopologicalSpace X] {s : Set X}
    (ν η : ℝ) (ψ ψ' ψ'' A : X→ℝ) (u v : ℕ→X→ℝ)
    (cψ : ContinuousOn ψ s) (cψ' : ContinuousOn ψ' s) (cψ'' : ContinuousOn ψ'' s)
    (cA : ContinuousOn A s) (cu : ∀ i≤2,ContinuousOn (u i) s) (cv : ∀ i≤2,ContinuousOn (v i) s) :
    ContinuousOn (fun z => localInteractionRemainder ν η (ψ z) (ψ' z) (ψ'' z) (A z)
      (fun i => u i z) (fun i => v i z)) s := by
  have U₀ := cu 0 (by decide)
  have U₁ := cu 1 (by decide)
  have U₂ := cu 2 (by decide)
  have V₀ := cv 0 (by decide)
  have V₁ := cv 1 (by decide)
  have V₂ := cv 2 (by decide)
  dsimp only [localInteractionRemainder]
  fun_prop
end KS.Stability