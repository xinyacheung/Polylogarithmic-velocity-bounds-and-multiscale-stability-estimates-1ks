import KS.Stability.SeparatedScales.ReceiverFrozenSixth
import KS.Stability.Ritz.ModeLedgerFrozenReference
open Set MeasureTheory
namespace KS.Stability.RitzModeLedger

/-- Literal reference arguments of the registered macro receiver, for every
subsequently chosen matching width and any positive margin below the certificate. -/
theorem FrozenReference.macro_inputs {Φ:ℝ→ℝ} {Ct:ℝ} (R:FrozenReference Φ Ct)
    {μ Bfit:ℝ} (hm:μ≤1/1200000) (bf:1≤Bfit) (H:ℝ) :
    let wₛ:=fun z=>flankReferenceProfile (31/25) (5/4) (Φ z)
    let bₛ:=fun z=> -(2*iteratedDeriv 2 wₛ z)
    let vₛ:=fun z=>(iteratedDeriv 4 wₛ z+(0:ℝ)*iteratedDeriv 2 wₛ z-deriv (wₛ*Φ) z)/2
    ContDiff ℝ 4 Φ ∧ |(0:ℝ)|≤Bfit ∧ Continuous wₛ ∧ Continuous bₛ ∧ Continuous vₛ ∧
    (∀ x,H≤|x| → |bₛ x|≤Ct*Real.exp (-(1/3:ℝ)*|x|) ∧ |vₛ x|≤Ct*Real.exp (-(1/3:ℝ)*|x|)) ∧
    ∀ (G : ℝ → ℝ),ContDiff ℝ 1 G → (∀ l u,AbsolutelyContinuousOnInterval (deriv G) l u) →
      Integrable (fun x => (deriv (deriv G) x)^2) →
      μ*((G 0)^2+(deriv G 0)^2+(∫ x,(deriv (deriv G) x)^2))≤
        ∫ x,wₛ x*(deriv (deriv G) x)^2+bₛ x*(deriv G x)^2+vₛ x*(G x)^2 := by
  intro wₛ bₛ vₛ
  refine ⟨R.regular.of_le (by decide),by rw [abs_zero];linarith,R.weight_continuous,R.bend_continuous,
    R.potential_continuous,(fun x _=>R.tail x),?_⟩
  intro G dg ad gi
  apply le_trans (mul_le_mul_of_nonneg_right hm ?_) (R.margin G dg ad gi)
  have n:0≤∫ x,(deriv (deriv G) x)^2:=integral_nonneg (fun _=>sq_nonneg _)
  positivity

theorem FrozenReference.sixth_cap {Φ:ℝ→ℝ} {Ct:ℝ} (R:FrozenReference Φ Ct) (x:ℝ) :
    |iteratedDeriv 6 Φ x|≤30124 := by
  apply (separated_scale_receiver_frozen_sixth Φ R.regular R.wave R.amplitude ?_ x).2.2
  intro y j h1 h4
  have H:=R.jets y j h1 h4
  rwa [show -(1/3:ℝ)*|y|= -(|y|/3) by ring] at H

end KS.Stability.RitzModeLedger
