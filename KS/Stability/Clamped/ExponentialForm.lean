import KS.Stability.Clamped.ExponentialJet

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Exact fourth- and second-order conjugation on the original weak H² jet.
Only the two zero traces enter; no classical fourth derivative is assumed. -/
theorem exp_second_pairs {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) (β : ℝ) :
    let X := cellExp β p
    let Y := cellExp β dp+β • X
    let Z := cellExp β z+(2*β) • cellExp β dp+β^2 • X
    inner ℝ z (cellExp (2*β) z+(4*β) • cellExp (2*β) dp+
      (4*β^2) • cellExp (2*β) p)=‖Z‖^2-6*β^2*‖Y‖^2+β^4*‖X‖^2 ∧
    inner ℝ (cellExp (2*β) p) z= -‖Y‖^2+β^2*‖X‖^2 := by
  intro X Y Z
  let x := cellExp β p
  let y := cellExp β dp
  let z' := cellExp β z
  have HJ := exp_zero_trace_jet H β
  have H1 := zero_jet_first_self HJ
  have H2 := (two_zero_jets_second_pair HJ HJ).1
  have hxy : inner ℝ x y= -β*‖x‖^2 := by
    change inner ℝ x (y+β • x)=0 at H1
    simp only [inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq] at H1
    linarith only [H1]
  have hxz : inner ℝ x z'= -‖y‖^2+2*β^2*‖x‖^2 := by
    change inner ℝ x (z'+(2*β) • y+β^2 • x) = -inner ℝ (y+β • x) (y+β • x) at H2
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,inner_smul_right,
      real_inner_self_eq_norm_sq] at H2
    rw [real_inner_comm x y,hxy] at H2
    nlinarith only [H2]
  have hyx : inner ℝ y x=inner ℝ x y := real_inner_comm _ _
  have hzx : inner ℝ z' x=inner ℝ x z' := real_inner_comm _ _
  have hzy : inner ℝ z' y=inner ℝ y z' := real_inner_comm _ _
  constructor
  · simp only [inner_add_right,inner_smul_right,← exp_inner]
    change inner ℝ z' z'+4*β*inner ℝ z' y+4*β^2*inner ℝ z' x=
      ‖z'+(2*β) • y+β^2 • x‖^2-6*β^2*‖y+β • x‖^2+β^4*‖x‖^2
    simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
      real_inner_smul_left,inner_smul_right]
    rw [hyx,hzx,hzy,hxy,hxz]
    simp only [real_inner_self_eq_norm_sq]
    ring
  · rw [real_inner_comm z (cellExp (2*β) p),← exp_inner]
    change inner ℝ z' x= -‖y+β • x‖^2+β^2*‖x‖^2
    simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
      real_inner_smul_left,inner_smul_right]
    rw [hyx,hzx,hxy,hxz]
    simp only [real_inner_self_eq_norm_sq]
    ring

noncomputable def expWeakForm (d β : ℝ) (b : CellCoeffs)
    (p dp z : CellL2) : ℝ :=
  -d⁻¹^4*inner ℝ z (cellExp (2*β) z+(4*β) • cellExp (2*β) dp+
    (4*β^2) • cellExp (2*β) p)-d⁻¹^2*inner ℝ (cellExp (2*β) p) z+
    inner ℝ (cellExp (2*β) p) (cellMultiplication b dp)

theorem exp_drift_identity (β : ℝ) (b : CellCoeffs) (p dp : CellL2) :
    inner ℝ (cellExp (2*β) p) (cellMultiplication b dp)=
      inner ℝ (cellExp β p) (cellMultiplication b (cellExp β dp)) := by
  rw [← exp_multiplier_comm]
  exact (mulC_pair_swap (cellExpC (2*β)) p (cellMultiplication b dp)).trans
    (exp_inner β p (cellMultiplication b dp)).symm

theorem exp_weak_form_identity {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) (d β : ℝ) (b : CellCoeffs) :
    let X := cellExp β p
    let Y := cellExp β dp+β • X
    let Z := cellExp β z+(2*β) • cellExp β dp+β^2 • X
    expWeakForm d β b p dp z=
      -d⁻¹^4*‖Z‖^2+(d⁻¹^2+6*β^2*d⁻¹^4)*‖Y‖^2-
      (β^4*d⁻¹^4+β^2*d⁻¹^2)*‖X‖^2+
      inner ℝ X (cellMultiplication b (Y-β • X)) := by
  intro X Y Z
  have H2 := exp_second_pairs H β
  unfold expWeakForm
  rw [H2.1,H2.2,exp_drift_identity]
  have he : Y-β • X=cellExp β dp := by dsimp [Y]; abel
  rw [he]
  change -d⁻¹^4*(‖Z‖^2-6*β^2*‖Y‖^2+β^4*‖X‖^2)-
      d⁻¹^2*(-‖Y‖^2+β^2*‖X‖^2)+_=_
  ring

/-- A dimensionless physical-frequency budget. It is intentionally stated
with V ≤ k³, so no fractional-power coercions enter the PDE consumer. -/
theorem davies_scalar_absorb (X Y N k a V : ℝ)
    (_hX : 0≤X) (hY : 0≤Y) (hN : 0≤N) (hk : 1≤k)
    (ha : |a|≤k) (hV : 0≤V) (hVk : V≤k^3) (hI : Y^2≤X*N) :
    -X^2+(1+6*a^2)*Y^2+V*N*Y+|a| *V*N^2+X^2/2≤64*k^4*N^2 := by
  have hk0 : 0≤k := le_trans zero_le_one hk
  have ha2 : a^2≤k^2 := by nlinarith [sq_abs a,mul_self_le_mul_self (abs_nonneg a) ha]
  have hcoef : 1+6*a^2≤7*k^2 := by nlinarith [sq_nonneg (k-1)]
  have h1 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg Y)
  have h2 := mul_le_mul_of_nonneg_right hVk (mul_nonneg hN hY)
  have h3 := mul_le_mul ha hVk hV hk0
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg N)
  have hy := mul_nonneg (sq_nonneg k) (sq_nonneg (Y-k*N))
  have hi := mul_le_mul_of_nonneg_left hI (show 0≤8*k^2 by positivity)
  have hx := sq_nonneg (X-8*k^2*N)
  nlinarith only [h1,h2,h4,hy,hi,hx,sq_nonneg X,
    mul_nonneg (show 0≤k^4 by positivity) (sq_nonneg N)]

end KS.Stability
