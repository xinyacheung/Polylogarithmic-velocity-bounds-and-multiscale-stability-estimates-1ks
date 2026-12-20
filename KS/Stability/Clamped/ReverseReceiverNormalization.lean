import KS.Stability.Estimates.ReceiverTerminalWeight
import KS.Stability.Clamped.ExponentialJet

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}

/-- The receiving cell alone fixes the offset. The exact mother half-density
is already in D.forward, so the terminal constant is ONE, not a width ratio. -/
theorem receiver_normalized_exp (D : NestedWallFamily T) (t : TimeInterval T)
    (β offset : ℝ) (I : Set ℝ) (g : CellL2)
    (hs : ∀ᵐ z ∂cellMeasure,z ∉ I → g z=0)
    (h : ∀ z ∈ I,β*((D.childLeft t+D.childWidth t*z-D.motherLeft t)/D.motherWidth t)≤offset) :
    ‖Real.exp (-offset) • cellExp β (D.forward t g)‖≤‖g‖ := by
  let a := Real.exp (-offset) • cellExpC β
  have cap (z : ℝ) (hz : z ∈ I) :
      |a ((D.childLeft t+D.childWidth t*z-D.motherLeft t)/D.motherWidth t)|≤1 := by
    change |Real.exp (-offset)*Real.exp (β*((D.childLeft t+D.childWidth t*z-D.motherLeft t)/D.motherWidth t))|≤1
    rw [abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _),← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    linarith only [h z hz]
  have H := receiver_terminal_weight D t a I g 1 zero_le_one hs cap
  change ‖cellMulC (Real.exp (-offset) • cellExpC β) (D.forward t g)‖≤1*‖g‖ at H
  rw [mulC_smul,one_mul] at H
  exact H

/-- Two receiving-normalized directions, with their combined square budget
written explicitly: using both directions costs at most TWO terminal norms. -/
theorem receiver_two_normalized_exp (D : NestedWallFamily T) (t : TimeInterval T)
    (κ lo hi : ℝ) (hκ : 0≤κ) (I : Set ℝ) (g : CellL2)
    (hs : ∀ᵐ z ∂cellMeasure,z ∉ I → g z=0)
    (h : ∀ z ∈ I,lo≤(D.childLeft t+D.childWidth t*z-D.motherLeft t)/D.motherWidth t ∧
      (D.childLeft t+D.childWidth t*z-D.motherLeft t)/D.motherWidth t≤hi) :
    let p := Real.exp (-(κ*hi)) • cellExp κ (D.forward t g)
    let m := Real.exp (-(-κ*lo)) • cellExp (-κ) (D.forward t g)
    ‖p‖≤‖g‖ ∧ ‖m‖≤‖g‖ ∧ ‖p‖^2+‖m‖^2≤2*‖g‖^2 := by
  intro p m
  have hp := receiver_normalized_exp D t κ (κ*hi) I g hs
    (fun z hz => mul_le_mul_of_nonneg_left (h z hz).2 hκ)
  have hm := receiver_normalized_exp D t (-κ) (-κ*lo) I g hs
    (fun z hz => mul_le_mul_of_nonpos_left (h z hz).1 (neg_nonpos.mpr hκ))
  refine ⟨hp,hm,?_⟩
  have hp2 := pow_le_pow_left₀ (norm_nonneg p) hp 2
  have hm2 := pow_le_pow_left₀ (norm_nonneg m) hm 2
  linarith only [hp2,hm2]

end KS.Stability
