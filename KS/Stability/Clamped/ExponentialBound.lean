import KS.Stability.Clamped.ExponentialForm

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem davies_scaled_absorb (d β k nx ny nz B J : ℝ)
    (hd : 0<d) (hk : 1≤k) (hx : 0≤nx) (hy : 0≤ny) (hz : 0≤nz)
    (hB0 : 0≤B) (hB : B≤k^3/d) (hβ : |β|≤d*k)
    (hI : ny^2≤nz*nx) (hJ : J≤nx*(B*(ny+|β| *nx))) :
    -d⁻¹^4*nz^2+(d⁻¹^2+6*β^2*d⁻¹^4)*ny^2-
      (β^4*d⁻¹^4+β^2*d⁻¹^2)*nx^2+J+d⁻¹^4/2*nz^2≤64*k^4*nx^2 := by
  let X := nz/d^2
  let Y := ny/d
  let a := β/d
  let V := d*B
  have ha : |a|≤k := by
    dsimp [a]
    rw [abs_div,abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr (by simpa only [mul_comm d k] using hβ)
  have hv : V≤k^3 := by
    have h := (le_div_iff₀ hd).mp hB
    dsimp [V]; nlinarith only [h]
  have hi : Y^2≤X*nx := by
    dsimp [Y,X]
    rw [div_pow,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hI (sq_nonneg d)
  have H := davies_scalar_absorb X Y nx k a V
    (div_nonneg hz (sq_nonneg d)) (div_nonneg hy hd.le) hx hk ha
    (mul_nonneg hd.le hB0) hv hi
  have hscale : -d⁻¹^4*nz^2+(d⁻¹^2+6*β^2*d⁻¹^4)*ny^2+d⁻¹^4/2*nz^2=
      -X^2+(1+6*a^2)*Y^2+X^2/2 := by
    dsimp [X,Y,a]
    simp only [div_eq_mul_inv,inv_pow]
    ring
  have hscaleJ : V*nx*Y+|a| *V*nx^2=nx*(B*(ny+|β| *nx)) := by
    dsimp [V,Y,a]
    rw [abs_div,abs_of_pos hd]
    field_simp
  have hpos : 0≤(β^4*d⁻¹^4+β^2*d⁻¹^2)*nx^2 := by positivity
  nlinarith only [H,hscale,hscaleJ,hJ,hpos]

theorem exp_weak_form_bound {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) (d β k : ℝ) (hd : 0<d) (hk : 1≤k)
    (b : CellCoeffs) (hb : ‖b‖≤k^3/d) (hβ : |β|≤d*k) :
    let X := cellExp β p
    let Z := cellExp β z+(2*β) • cellExp β dp+β^2 • X
    expWeakForm d β b p dp z+d⁻¹^4/2*‖Z‖^2≤64*k^4*‖X‖^2 := by
  intro X Z
  let Y := cellExp β dp+β • X
  have HJ := exp_zero_trace_jet H β
  have hi : ‖Y‖^2≤‖Z‖*‖X‖ := zero_jet_interpolation HJ
  have hnorm : ‖Y-β • X‖≤‖Y‖+|β| *‖X‖ := by
    simpa only [norm_smul,Real.norm_eq_abs] using norm_sub_le Y (β • X)
  have hJ : inner ℝ X (cellMultiplication b (Y-β • X))≤
      ‖X‖*(‖b‖*(‖Y‖+|β| *‖X‖)) := by
    apply (le_abs_self _).trans
    apply (abs_real_inner_le_norm X (cellMultiplication b (Y-β • X))).trans
    exact mul_le_mul_of_nonneg_left ((cell_product_bound b (Y-β • X)).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg b))) (norm_nonneg X)
  rw [exp_weak_form_identity H d β b]
  exact davies_scaled_absorb d β k ‖X‖ ‖Y‖ ‖Z‖ ‖b‖ _ hd hk
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hb hβ hi hJ

end KS.Stability
