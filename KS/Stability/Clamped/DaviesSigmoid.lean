import KS.Stability.Clamped.DaviesScale


namespace KS.Stability

private noncomputable def sigmoid (x : ℝ) := (1+Real.exp (-x))⁻¹

private theorem sig_pos (x : ℝ) : 0 < sigmoid x := by unfold sigmoid; positivity
private theorem sig_le (x : ℝ) : sigmoid x ≤ 1 := by
  unfold sigmoid
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-x)])
private theorem sig_diff (x : ℝ) : HasDerivAt sigmoid (sigmoid x*(1-sigmoid x)) x := by
  have H := (((hasDerivAt_neg' x).exp).const_add 1).inv (by positivity)
  exact H.congr_deriv (by dsimp [sigmoid]; field_simp; ring)
private theorem sig_smooth : ContDiff ℝ 4 sigmoid := by
  unfold sigmoid
  exact (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).inv (fun x => by change 1 + Real.exp (-x) ≠ 0; positivity)
/-- Bounded exponential weight anchored at the near edge of a receiving
cell. Negative k selects the opposite propagation direction. -/
noncomputable def daviesWeight (k z x : ℝ) := sigmoid (k*(x-z))

theorem davies_weight_caps (k z : ℝ) :
    ContDiff ℝ 4 (daviesWeight k z) ∧ ∀ x, let w := daviesWeight k z
      0 < w x ∧ w x ≤ 1 ∧ |deriv w x| ≤ abs k * w x ∧
      |iteratedDeriv 2 w x| ≤ k^2*w x ∧ |iteratedDeriv 4 w x| ≤ 9*k^4*w x := by
  let w := daviesWeight k z
  let f := fun x => w x*(1-w x)
  let g := fun x => 1-2*w x
  have hw (x : ℝ) : HasDerivAt w (k*f x) x := by
    exact ((sig_diff _).comp x (((hasDerivAt_id x).sub_const z).const_mul k)).congr_deriv
      (by dsimp [w,f,daviesWeight]; ring)
  have hf (x : ℝ) : HasDerivAt f (k*f x*g x) x :=
    ((hw x).mul ((hw x).const_sub 1)).congr_deriv (by dsimp [g,f]; ring)
  have hg (x : ℝ) : HasDerivAt g (-2*k*f x) x :=
    (((hw x).const_mul 2).const_sub 1).congr_deriv (by ring)
  have H₁ : deriv w = fun x => k*f x := funext fun x => (hw x).deriv
  have H₂ : iteratedDeriv 2 w = fun x => k^2*f x*g x := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,H₁]
    exact funext fun x => (((hf x).const_mul k).congr_deriv (by ring)).deriv
  have H₃ : iteratedDeriv 3 w = fun x => k^3*f x*((g x)^2-2*f x) := by
    rw [iteratedDeriv_succ,H₂]
    exact funext fun x => ((((hf x).const_mul (k^2)).mul (hg x)).congr_deriv (by ring)).deriv
  have H₄ : iteratedDeriv 4 w = fun x => k^4*f x*g x*((g x)^2-8*f x) := by
    rw [iteratedDeriv_succ,H₃]
    exact funext fun x => ((((hf x).const_mul (k^3)).mul (((hg x).pow 2).sub ((hf x).const_mul 2))).congr_deriv
      (by simp only [Pi.sub_apply,Pi.pow_apply]; ring)).deriv
  refine ⟨sig_smooth |>.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)),?_⟩
  intro x
  change 0 < w x ∧ w x ≤ 1 ∧ _
  have h₀ : 0 < w x := sig_pos _
  have h₁ : w x ≤ 1 := sig_le _
  have hF : 0 ≤ f x := mul_nonneg h₀.le (sub_nonneg.mpr h₁)
  have hF' : f x ≤ w x := by dsimp [f]; nlinarith only [sq_nonneg (w x)]
  have hG : |g x| ≤ 1 := abs_le.mpr (by dsimp [g]; constructor <;> linarith)
  have hG₂ : (g x)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hG 2
  have hB : |(g x)^2-8*f x| ≤ 9 := abs_le.mpr (by constructor <;> linarith only [sq_nonneg (g x),hG₂,hF,hF',h₁])
  refine ⟨h₀,h₁,?_,?_,?_⟩
  · change |deriv w x| ≤ _
    rw [H₁,abs_mul,abs_of_nonneg hF]
    exact mul_le_mul_of_nonneg_left hF' (abs_nonneg _)
  · change |iteratedDeriv 2 w x| ≤ _
    rw [H₂,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg k),abs_of_nonneg hF]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left hF' (sq_nonneg k)) hG (abs_nonneg _) (mul_nonneg (sq_nonneg k) h₀.le)
  · change |iteratedDeriv 4 w x| ≤ _
    simp only [H₄,abs_mul,abs_of_nonneg (show 0 ≤ k^4 by positivity),abs_of_nonneg hF]
    calc
      _ ≤ (k^4*w x)*1*9 := by gcongr
      _ = _ := by ring

theorem davies_weight_separation (k z x d : ℝ) :
    (0 ≤ k*(x-z) → 1/2 ≤ daviesWeight k z x) ∧
    (k*(x-z) ≤ -d → daviesWeight k z x ≤ Real.exp (-d)) := by
  constructor
  · intro h
    change 1/2 ≤ (1+Real.exp (-(k*(x-z))))⁻¹
    rw [← one_div,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)]
  · intro h
    let u := k*(x-z)
    change (1+Real.exp (-u))⁻¹ ≤ _
    have H : (1+Real.exp (-u))⁻¹ ≤ (Real.exp (-u))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) (by linarith)
    rw [← Real.exp_neg,neg_neg] at H
    exact H.trans (Real.exp_le_exp.mpr h)
end KS.Stability