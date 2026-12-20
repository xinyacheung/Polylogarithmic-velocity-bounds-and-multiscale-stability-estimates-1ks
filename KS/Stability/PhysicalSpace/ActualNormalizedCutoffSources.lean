import KS.Stability.PhysicalSpace.ActualNormalizedCutoffFourier

open Set Filter
open scoped FourierTransform ContDiff BigOperators

namespace KS.Stability

/-- All source slots for the same localized equation. Only the
(-χv²/2) slot reaches the core; the other inputs are supported
where derivatives of the spatial cutoff are active. -/
noncomputable def realLocalCutoffSource (ε : ℝ) (χ v : ℝ → ℝ) (j : Fin 4) (x : ℝ) : ℝ :=
  match j.val with
  | 0 => -iteratedDeriv 4 χ x*v x-ε*iteratedDeriv 2 χ x*v x+deriv χ x*(v x)^2/2
  | 1 => 4*iteratedDeriv 3 χ x*v x+2*ε*deriv χ x*v x-χ x*(v x)^2/2
  | 2 => -6*iteratedDeriv 2 χ x*v x
  | _ => 4*deriv χ x*v x

/-- Coercion of a real Cⁿ field to the real subspace of the complex
Fourier realization commutes with the genuine spatial jets. -/
theorem iteratedDeriv_comp_coeReal (v : ℝ → ℝ) (n : ℕ)
    (hv : ContDiff ℝ n v) :
    iteratedDeriv n (fun x => (v x : ℂ)) = fun x => ((iteratedDeriv n v x : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hN : ((n : ℕ) : ℕ∞ω) ≤ (n+1 : ℕ) := by exact_mod_cast n.le_succ
      rw [iteratedDeriv_succ,ih (hv.of_le hN)]
      funext x
      have hdiff : Differentiable ℝ (iteratedDeriv n v) :=
        (contDiff_iff_iteratedDeriv.mp hv).2 n (by exact_mod_cast n.lt_succ_self)
      have hd := ((hdiff x).hasDerivAt.ofReal_comp).deriv
      simpa only [iteratedDeriv_succ] using hd

/-- The normalized real cutoff equation in the four precise
source slots, before the Bochner or Fourier time integrations. -/
theorem physicalKSNormalizedVelocity_four_source_slots (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {p s x₀ r τ : ℝ} (ht : 0 < s+r^4*τ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ) (x : ℝ) :
    let v := physicalKSNormalizedVelocity φ hφ p s x₀ r τ
    let V := χ*v
    HasDerivAt (fun z => χ x*physicalKSNormalizedVelocity φ hφ p s x₀ r z x)
      (-(iteratedDeriv 4 V x)-r^2*iteratedDeriv 2 V x+
        ∑ j : Fin 4,iteratedDeriv j.val (realLocalCutoffSource (r^2) χ v j) x) τ := by
  dsimp only
  let v := physicalKSNormalizedVelocity φ hφ p s x₀ r τ
  let v₀ := fun y => χ y*(v y)^2/2
  let v₁ := iteratedDeriv 3 χ*v
  let v₂ := deriv χ*v
  have hv : ContDiff ℝ 4 v := physicalKSNormalizedVelocity_space_smooth φ hφ ht
  have hv' := (hv.differentiable (by norm_num) x).hasDerivAt
  have hχ₃ : ContDiff ℝ 1 (iteratedDeriv 3 χ) := by
    have H₁ : ContDiff ℝ 3 (deriv χ) := hχ.deriv'
    have H₂ : ContDiff ℝ 2 (deriv (deriv χ)) := H₁.deriv'
    rw [show (3 : ℕ) = 2+1 by decide,iteratedDeriv_succ,
      show (2 : ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
    exact H₂.deriv'
  have D₀ : DifferentiableAt ℝ v₀ x :=
    (((hχ.differentiable (by norm_num) x).mul (hv'.differentiableAt.pow 2)).div_const 2)
  have D₁ : DifferentiableAt ℝ v₁ x :=
    (hχ₃.differentiable (by norm_num) x).mul hv'.differentiableAt
  have D₂ : DifferentiableAt ℝ v₂ x := by
    have hχ₁ : ContDiff ℝ 3 (deriv χ) := hχ.deriv'
    exact (hχ₁.differentiable (by norm_num) x).mul hv'.differentiableAt
  have first : deriv (realLocalCutoffSource (r^2) χ v 1) x =
      4*deriv v₁ x+(2*r^2)*deriv v₂ x-deriv v₀ x := by
    have hf := (((D₁.hasDerivAt.const_mul 4).fun_add (D₂.hasDerivAt.const_mul (2*r^2))).fun_sub
      D₀.hasDerivAt).deriv
    have e : realLocalCutoffSource (r^2) χ v 1 = fun y => 4*v₁ y+(2*r^2)*v₂ y-v₀ y := by
      funext y
      simp only [realLocalCutoffSource,Fin.val_one, v₁,v₂,v₀,Pi.mul_apply]
      ring
    rw [e]
    exact hf
  have second : iteratedDeriv 2 (realLocalCutoffSource (r^2) χ v 2) x =
      -6*iteratedDeriv 2 (iteratedDeriv 2 χ*v) x := by
    have e : realLocalCutoffSource (r^2) χ v 2 = fun y => -6*(iteratedDeriv 2 χ*v) y := by
      funext y
      norm_num [realLocalCutoffSource]
      ring
    rw [e,iteratedDeriv_const_mul_field]
  have third : iteratedDeriv 3 (realLocalCutoffSource (r^2) χ v 3) x =
      4*iteratedDeriv 3 v₂ x := by
    have e : realLocalCutoffSource (r^2) χ v 3 = fun y => 4*v₂ y := by
      funext y
      norm_num [realLocalCutoffSource,v₂,Pi.mul_apply]
      ring
    rw [e,iteratedDeriv_const_mul_field]
  have H := physicalKSNormalizedVelocity_cutoff φ hφ (p := p) (x₀ := x₀) ht χ hχ x
  change HasDerivAt (fun z => χ x*physicalKSNormalizedVelocity φ hφ p s x₀ r z x) _ τ at H
  apply H.congr_deriv
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Fin.val_succ,Fin.val_zero,Nat.reduceAdd,
    iteratedDeriv_zero,iteratedDeriv_one]
  change _ = _ + (realLocalCutoffSource (r^2) χ v 0 x +
    (deriv (realLocalCutoffSource (r^2) χ v 1) x+
      (iteratedDeriv 2 (realLocalCutoffSource (r^2) χ v 2) x+
        iteratedDeriv 3 (realLocalCutoffSource (r^2) χ v 3) x)))
  rw [first,second,third]
  have hzero : realLocalCutoffSource (r^2) χ v 0 x =
      -iteratedDeriv 4 χ x*v x-r^2*iteratedDeriv 2 χ x*v x+deriv χ x*(v x)^2/2 := rfl
  rw [hzero]
  dsimp only [v₀,v₁,v₂,v]
  ring

end KS.Stability
