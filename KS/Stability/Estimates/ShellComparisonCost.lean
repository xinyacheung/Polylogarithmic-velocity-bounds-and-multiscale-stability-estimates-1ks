import KS.Stability.Estimates.NestedCutoff

open MeasureTheory
namespace KS.Stability

/-- Bounded cutoff derivatives and the relative velocity multiply a product
of *separate* forward and adjoint jet sizes on the lateral shell. -/
theorem shell_pairing_cost (f f₁ f₂ g g₁ g₂ : ℂ) (b c v L₁ L₂ Lᵥ X Y : ℝ)
    (hb : |b| ≤ L₁) (hc : |c| ≤ L₂) (hv : |v*b| ≤ Lᵥ)
    (hf : ‖f‖ ≤ X) (hf₁ : ‖f₁‖ ≤ X) (hf₂ : ‖f₂‖ ≤ X)
    (hg : ‖g‖ ≤ Y) (hg₁ : ‖g₁‖ ≤ Y) (hg₂ : ‖g₂‖ ≤ Y) :
    ‖-f₂*star (2*(b : ℂ)*g₁+(c : ℂ)*g) + (2*(b : ℂ)*f₁+(c : ℂ)*f)*star g₂ +
      (b : ℂ)*f₁*star g-f*star ((b : ℂ)*g₁)+((v*b : ℝ) : ℂ)*f*star g‖ ≤
      (6*L₁+2*L₂+Lᵥ)*X*Y := by
  have hb₀ := (abs_nonneg _).trans hb
  have hc₀ := (abs_nonneg _).trans hc
  have hv₀ := (abs_nonneg _).trans hv
  have hx := (norm_nonneg _).trans hf
  have hy := (norm_nonneg _).trans hg
  have he (z z₁ : ℂ) (K : ℝ) (hz : ‖z‖ ≤ K) (hz₁ : ‖z₁‖ ≤ K) :
      ‖2*(b : ℂ)*z₁+(c : ℂ)*z‖ ≤ (2*L₁+L₂)*K := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    norm_num only [Complex.norm_ofNat]
    rw [add_mul]
    exact add_le_add (mul_le_mul (by linarith : 2*|b| ≤ 2*L₁) hz₁ (norm_nonneg _) (by positivity))
      (mul_le_mul hc hz (norm_nonneg _) hc₀)
  let u := -f₂*star (2*(b : ℂ)*g₁+(c : ℂ)*g)
  let w := (2*(b : ℂ)*f₁+(c : ℂ)*f)*star g₂
  let r := (b : ℂ)*f₁*star g
  let s := f*star ((b : ℂ)*g₁)
  let z := ((v*b : ℝ) : ℂ)*f*star g
  have h (a d : ℂ) {A D : ℝ} (ha : ‖a‖ ≤ A) (hd : ‖d‖ ≤ D) :
      ‖a*star d‖ ≤ A*D := by
    rw [norm_mul,norm_star]; exact mul_le_mul ha hd (norm_nonneg _) ((norm_nonneg _).trans ha)
  have hcoef (k : ℝ) (a : ℂ) {K A : ℝ} (hk : |k| ≤ K) (ha : ‖a‖ ≤ A) : ‖(k : ℂ)*a‖ ≤ K*A := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hk ha (norm_nonneg _) ((abs_nonneg _).trans hk)
  have hu : ‖u‖ ≤ X*((2*L₁+L₂)*Y) := h _ _ ((norm_neg _).trans_le hf₂) (he _ _ _ hg hg₁)
  have hw : ‖w‖ ≤ (2*L₁+L₂)*X*Y := h _ _ (he _ _ _ hf hf₁) hg₂
  have hr : ‖r‖ ≤ L₁*X*Y := h _ _ (hcoef _ _ hb hf₁) hg
  have hs : ‖s‖ ≤ X*(L₁*Y) := h _ _ hf (hcoef _ _ hb hg₁)
  have hZ : ‖z‖ ≤ Lᵥ*X*Y := h _ _ (hcoef _ _ hv hf) hg
  change ‖u+w+r-s+z‖ ≤ _
  linarith only [norm_add_le (u+w+r-s) z,norm_sub_le (u+w+r) s,norm_add_le (u+w) r,
    norm_add_le u w,hu,hw,hr,hs,hZ]

end KS.Stability
