import KS.Stability.Estimates.PiecewiseMotherJets
import KS.Stability.Clamped.ReverseReceiverNormalization
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
theorem piecewise_mother_receiver {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {M : ℝ} {L R : ℝ → ℝ} {a b : ℝ} {S : WallOp} (flow : WallFlow φ hφ M L R a b S)
    (u κ k : ℝ) (hk : 1≤k) (hκ : |κ|≤k) (hκ₀ : 0≤κ) (ha : 0<a)
    (hw : ∀ t∈Icc a b,L t<R t)
    (hU : ∀ t∈Icc a b,∀ x∈Icc (L t) (R t), |physicalKSHeightSlope φ hφ t x-u|≤k^3)
    (hM : ∀ t∈Icc a b,∀ x∈Icc (L t) (R t),deriv (physicalKSHeightSlope φ hφ t) x≤M)
    {T : ℝ≥0} (D : NestedWallFamily T) (t : TimeInterval T) (lo hi : ℝ) (I : Set ℝ)
    (g : CellL2) (hs : ∀ᵐ z ∂cellMeasure,z ∉ I → g z=0)
    (h : ∀ z ∈ I,D.childLeft t+D.childWidth t*z∈Icc (L b+(R b-L b)*lo) (L b+(R b-L b)*hi))
    (hwidth : 0<R b-L b) (sameWidth : R b-L b=D.motherWidth t) (sameLeft : L b=D.motherLeft t) :
    let o₁ := L b-u*b+(R b-L b)*hi
    let o₂ := L b-u*b+(R b-L b)*lo
    ∃ J : ℝ,PiecewiseMotherJets φ hφ M L R o₁ o₂ u κ k a b (D.forward t g)
      (ContinuousLinearMap.adjoint S (D.forward t g)) J ∧ 0≤J ∧ J≤156*‖g‖^2*Real.exp (129*k^4*(b-a)) := by
  intro o₁ o₂
  obtain ⟨J,trace,nonneg,P⟩ := piecewise_mother_reserve flow o₁ o₂ u κ k hk hκ ha hw hU hM (D.forward t g)
  have pay := (receiver_two_normalized_exp D t (κ*(R b-L b)) lo hi (mul_nonneg hκ₀ hwidth.le) I g hs (by
    intro z hz
    rw [←sameLeft,←sameWidth]
    have K := h z hz
    exact ⟨(le_div_iff₀ hwidth).mpr (by linarith only [K.1]),(div_le_iff₀ hwidth).mpr (by linarith only [K.2])⟩)).2.2
  have H : motherEndpointEnergy L R o₁ o₂ u κ b (D.forward t g)≤2*‖g‖^2 := by
    unfold motherEndpointEnergy wallObservation
    dsimp only [o₁,o₂]
    rw [show κ*(L b-(L b-u*b+(R b-L b)*hi)-u*b)= -(κ*(R b-L b)*hi) by ring,
      show -κ*(L b-(L b-u*b+(R b-L b)*lo)-u*b)= -(-(κ*(R b-L b))*lo) by ring,
      show -κ*(R b-L b)= -(κ*(R b-L b)) by ring]
    exact pay
  have E : 0≤motherEndpointEnergy L R o₁ o₂ u κ a (ContinuousLinearMap.adjoint S (D.forward t g)) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have bound := mul_le_mul_of_nonneg_right H (Real.exp_pos (129*k^4*(b-a))).le
  exact ⟨J,trace,nonneg,by linarith only [P,E,bound]⟩
end KS.Stability