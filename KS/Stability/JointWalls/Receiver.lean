import KS.Stability.Estimates.PiecewiseMotherReceiver
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Only the outermost receiver is normalized. Physical support on the
endpoint's true nested cell pays for both tilts. -/
theorem joint_wall_receiver (L R : ℝ → ℝ) (b u κ : ℝ) (hκ₀ : 0≤κ)
    {T : ℝ≥0} (D : NestedWallFamily T) (t : TimeInterval T) (lo hi : ℝ) (I : Set ℝ)
    (g : CellL2) (hs : ∀ᵐ z ∂cellMeasure,z ∉ I → g z=0)
    (h : ∀ z ∈ I,D.childLeft t+D.childWidth t*z∈Icc (L b+(R b-L b)*lo) (L b+(R b-L b)*hi))
    (hwidth : 0<R b-L b) (sameWidth : R b-L b=D.motherWidth t) (sameLeft : L b=D.motherLeft t) :
    let o₁ := L b-u*b+(R b-L b)*hi
    let o₂ := L b-u*b+(R b-L b)*lo
    motherEndpointEnergy L R o₁ o₂ u κ b (D.forward t g)≤2*‖g‖^2 := by
  intro o₁ o₂
  have pay := (receiver_two_normalized_exp D t (κ*(R b-L b)) lo hi (mul_nonneg hκ₀ hwidth.le) I g hs (by
    intro z hz
    rw [←sameLeft,←sameWidth]
    have K := h z hz
    exact ⟨(le_div_iff₀ hwidth).mpr (by linarith only [K.1]),(div_le_iff₀ hwidth).mpr (by linarith only [K.2])⟩)).2.2
  unfold motherEndpointEnergy wallObservation
  dsimp only [o₁,o₂]
  rw [show κ*(L b-(L b-u*b+(R b-L b)*hi)-u*b)= -(κ*(R b-L b)*hi) by ring,
    show -κ*(L b-(L b-u*b+(R b-L b)*lo)-u*b)= -(-(κ*(R b-L b))*lo) by ring,
    show -κ*(R b-L b)= -(κ*(R b-L b)) by ring]
  exact pay
end KS.Stability