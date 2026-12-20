import KS.Stability.Clamped.ExponentialBound

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem reverse_exp_drift_identity (β : ℝ) (b : CellCoeffs) (p dp : CellL2) :
    inner ℝ p (cellMultiplication b
      (cellExp (2*β) dp+(2*β) • cellExp (2*β) p))=
    inner ℝ (cellExp β p) (cellMultiplication b
      (cellExp β dp+(2*β) • cellExp β p)) := by
  have h1 := exp_inner β p (cellMultiplication b dp)
  have h2 := exp_inner β p (cellMultiplication b p)
  simp only [exp_multiplier_comm] at h1 h2
  simp only [map_add,map_smul,inner_add_right,inner_smul_right]
  rw [← h1,← h2]

/-- The actual reverse AGE weak form, without differentiating the drift.
Its conjugated drift contains Y + βX, not the forward minus sign. -/
theorem reverse_exponential_form_bound
    {p dp z : CellL2} (H : CellZeroTraceJet p dp z)
    (d β k : ℝ) (hd : 0<d) (hk : 1≤k) (hβ : |β|≤d*k)
    (b : CellCoeffs) (hb : ‖b‖≤k^3/d) :
    let X := cellExp β p
    let Z := cellExp β z+(2*β) • cellExp β dp+β^2 • X
    let q := cellExp (2*β) p
    let dq := cellExp (2*β) dp+(2*β) • q
    let ddq := cellExp (2*β) z+(4*β) • cellExp (2*β) dp+(4*β^2) • q
    (-d⁻¹^4)*inner ℝ z ddq+inner ℝ p
      ((-d⁻¹^2) • ddq+cellMultiplication b dq)+d⁻¹^4/2*‖Z‖^2≤64*k^4*‖X‖^2 := by
  intro X Z q dq ddq
  let Y := cellExp β dp+β • X
  have htwo : 2*(2*β)=4*β := by ring
  have hsq : (2*β)^2=4*β^2 := by ring
  have HQ : CellZeroTraceJet q dq ddq := by
    simpa only [htwo,hsq] using exp_zero_trace_jet H (2*β)
  have hsecond := (two_zero_jets_second_pair H HQ).2
  have hpairs := exp_second_pairs H β
  have hi : ‖Y‖^2≤‖Z‖*‖X‖ := zero_jet_interpolation (exp_zero_trace_jet H β)
  have hy : cellExp β dp+(2*β) • X=Y+β • X := by
    dsimp only [Y]
    rw [show 2*β=β+β by ring,add_smul]
    abel
  have hnorm : ‖Y+β • X‖≤‖Y‖+|β| *‖X‖ := by
    simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le Y (β • X)
  have hJ : inner ℝ X (cellMultiplication b (Y+β • X))≤
      ‖X‖*(‖b‖*(‖Y‖+|β| *‖X‖)) := by
    apply (le_abs_self _).trans
    apply (abs_real_inner_le_norm X (cellMultiplication b (Y+β • X))).trans
    exact mul_le_mul_of_nonneg_left ((cell_product_bound b (Y+β • X)).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg b))) (norm_nonneg X)
  have he : (-d⁻¹^4)*inner ℝ z ddq+inner ℝ p
      ((-d⁻¹^2) • ddq+cellMultiplication b dq)=
      -d⁻¹^4*‖Z‖^2+(d⁻¹^2+6*β^2*d⁻¹^4)*‖Y‖^2-
        (β^4*d⁻¹^4+β^2*d⁻¹^2)*‖X‖^2+inner ℝ X (cellMultiplication b (Y+β • X)) := by
    rw [hpairs.1,inner_add_right,inner_smul_right,hsecond,hpairs.2]
    have hD := reverse_exp_drift_identity β b p dp
    change inner ℝ p (cellMultiplication b dq)=
      inner ℝ X (cellMultiplication b (cellExp β dp+(2*β) • X)) at hD
    rw [hD,hy]
    ring
  rw [he]
  exact davies_scaled_absorb d β k ‖X‖ ‖Y‖ ‖Z‖ ‖b‖ _ hd hk
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hb hβ hi hJ

end KS.Stability

