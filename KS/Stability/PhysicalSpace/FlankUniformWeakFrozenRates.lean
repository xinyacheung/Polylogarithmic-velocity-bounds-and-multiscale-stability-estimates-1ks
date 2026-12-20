import KS.Stability.PhysicalSpace.FlankActualReferenceErrors
import KS.Stability.Estimates.FrozenReferenceWeakCoefficients

namespace KS.Stability

/-- 7441 W3 on the actual weak region. The genuine lower amplitude
floor suffices for the normalization, regardless of the location of
the flank samples. The cap is on the derivatives of the actual slope. -/
theorem physicalTwoFlank_uniform_weak_frozen_rates {r₀ r₁ C_U : ℝ}
    (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁) (hpos : 0 < 1-3*r₁^4/20) (hC : 0 ≤ C_U) :
    ∃ B₂ B₀ : ℝ, 0 ≤ B₂ ∧ 0 ≤ B₀ ∧
      ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r) (K : ℝ) (_ : 1 ≤ K) {t : ℝ} (x : ℝ),
      let U := physicalKSHeightSlope φ hφ
      let m := physicalTwoFlankCenter φ hφ r hr
      let a := physicalTwoFlankAmplitude φ hφ r hr K
      let v := (U t x-m t x)/a t x
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
      let f := fun j => iteratedDeriv j (flankReferenceProfile r₀ r₁) v
      let J := fun j => iteratedDeriv j (U t) x/a t x
      let F₂ := f 1*J 2+f 2*(J 1)^2
      let F₄ := f 1*J 4+4*f 2*J 1*J 3+3*f 2*(J 2)^2+
        6*f 3*(J 1)^2*J 2+f 4*(J 1)^4
      let T₀ := F₄+F₂-w t x*deriv (U t) x+f 1*(J 4+J 2)
      (∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j (U t) x| ≤ C_U*K^(1+(j : ℝ)/3)) →
      |F₂| ≤ B₂*K^(2/3 : ℝ) ∧ |T₀| ≤ B₀*K^(4/3 : ℝ) := by
  have H (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, 0 < j →
      |iteratedDeriv j (flankReferenceProfile r₀ r₁) x| ≤ A := by
    by_cases hj : 0 < j
    · obtain ⟨A,hA,h⟩ := flankReferenceProfile_positive_derivatives_bounded h₀ h₁ j hj
      exact ⟨A,hA,fun x _ => h x⟩
    · exact ⟨0,le_rfl,fun x h => (hj h).elim⟩
  choose D hD₀ hD using H
  let A := ∑ j ∈ Finset.Icc 1 (4 : ℕ), D j
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => hD₀ j
  let B := 1+C_U
  have hB : 1 ≤ B := le_add_of_nonneg_right hC
  refine ⟨3*A*B^2,42*A*B^4+B,by positivity,by positivity,?_⟩
  intro φ hφ r hr K hK t x
  dsimp only
  intro hu
  let U := physicalKSHeightSlope φ hφ
  let m := physicalTwoFlankCenter φ hφ r hr
  let a := physicalTwoFlankAmplitude φ hφ r hr K
  let v := (U t x-m t x)/a t x
  let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
  let f := fun j => iteratedDeriv j (flankReferenceProfile r₀ r₁) v
  let J := fun j => iteratedDeriv j (U t) x/a t x
  let k := K^(1/3 : ℝ)
  have hk : 1 ≤ k := Real.one_le_rpow hK (by norm_num)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hp (j : ℕ) : k^j = K^((j : ℝ)/3) := by
    dsimp only [k]
    rw [← Real.rpow_natCast (K^(1/3 : ℝ)) j,← Real.rpow_mul hK0.le]
    congr 1
    ring
  have hKa : K ≤ a t x := physicalTwoFlankAmplitude_ge φ hφ r hr hK0 t x
  have ha0 : 0 < a t x := hK0.trans_le hKa
  obtain ⟨hw₀,hw₁,hw₂⟩ := physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hpos t x
  have hw : |w t x| ≤ 1 := by rw [abs_of_pos (hw₀.trans_le hw₁)]; exact hw₂
  have hf (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) : |f i| ≤ A :=
    (hD i v hi).trans (Finset.single_le_sum (f := D) (fun j _ => hD₀ j)
      (Finset.mem_Icc.mpr ⟨hi,hi'⟩))
  have hCB : C_U ≤ B := by dsimp only [B]; linarith
  have hJ (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) : |J i| ≤ B*k^i := by
    change |iteratedDeriv i (U t) x/a t x| ≤ B*k^i
    rw [abs_div,abs_of_pos ha0]
    apply (div_le_iff₀ ha0).mpr
    calc
      _ ≤ C_U*K^(1+(i : ℝ)/3) := hu i hi hi'
      _ = C_U*k^i*K := by rw [Real.rpow_add hK0,Real.rpow_one,hp]; ring
      _ ≤ B*k^i*a t x :=
        mul_le_mul (mul_le_mul_of_nonneg_right hCB (pow_nonneg (zero_le_one.trans hk) i))
          hKa hK0.le (by positivity)
  have hq : |deriv (U t) x| ≤ B*k^4 := by
    rw [hp]
    have H := hu 1 (by decide) (by decide)
    norm_num [iteratedDeriv_one] at H ⊢
    exact H.trans (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg hK0.le _))
  obtain ⟨e₂,e₀⟩ := frozen_reference_weak_coefficients f J A B k (w t x) (deriv (U t) x)
    hA hB hk hw hq hf hJ
  simpa only [hp, Nat.cast_ofNat] using And.intro e₂ e₀



end KS.Stability
