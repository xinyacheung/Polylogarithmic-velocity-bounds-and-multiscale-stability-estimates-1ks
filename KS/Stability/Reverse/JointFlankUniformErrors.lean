import KS.Stability.PhysicalSpace.FlankActualReferenceErrors
import KS.Stability.Reverse.JointFlankPotentialMaterial
import KS.Stability.Reverse.JointGalileanFrozenJets

open Set Filter MeasureTheory SchwartzMap

namespace KS.Stability

/-- On the active part of the actual reference profile, the material
parameter price has one fixed constant. Outside that part the
material parameter error vanishes exactly. This coefficient is
independent of the background, test, and cell. -/
theorem reverse_joint_flank_material_uniform
    {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : H1)
      (hφ : star (h1ToL2 φ) = h1ToL2 φ) {t : ℝ} (_ : 0 < t)
      (x M c d speed : ℝ) (hM : 1 ≤ M) (_ : 0 ≤ d)
      (_ : |physicalKSHeightSlope φ hφ t x-speed| ≤ M)
      (_ : ∀ y, (M^(-1/3+d))⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 →
        |physicalKSHeightSlope φ hφ t y-speed| ≤ M)
      (_ : ∀ y, (-(M^(-1/3+d)))⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 →
        |physicalKSHeightSlope φ hφ t y-speed| ≤ M),
      let r := M^(-1/3+d)
      let hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _
      let K := M^(1-c)
      let U := physicalKSHeightSlope φ hφ
      let m := physicalTwoFlankCenter φ hφ r hr
      let a := physicalTwoFlankAmplitude φ hφ r hr K
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
      let v := (U t x-m t x)/a t x
      let fp := deriv (flankReferenceProfile r₀ r₁) v
      let V := iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-
        deriv (w t*U t) x-deriv (fun τ => w τ x) t
      let V₀ := iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-w t x*deriv (U t) x+
        fp*(iteratedDeriv 4 (U t) x+iteratedDeriv 2 (U t) x)/a t x
      |V-V₀| ≤ B*M^(4/3+c-d) := by
  obtain ⟨A,hA,hAf⟩ := flankReferenceProfile_positive_derivatives_bounded h₀ h₁ 1 (by norm_num)
  obtain ⟨C,hC,hCf⟩ := flankAmplitudeFloor_positive_derivatives_bounded 1 (by norm_num)
  let D := fun j => ∫ y, |(schwartzDerivative j unitFlankKernel y).re|
  have hD (j : ℕ) : 0 ≤ D j := integral_nonneg (fun _ => abs_nonneg _)
  have hD' : 0 ≤ 2*D 4+2*D 2+2*D 1 := by positivity
  have hr₁ : 0 ≤ r₁ := h₀.trans h₁.le
  let B := A*(1+r₁*C)*(2*D 4+2*D 2+2*D 1)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B,hB,?_⟩
  intro φ hφ t ht x M c d speed hM hd hCen hL hR
  dsimp only
  let r := M^(-1/3+d)
  let K := M^(1-c)
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hr : 0 < r := Real.rpow_pos_of_pos hM0 _
  let U := physicalKSHeightSlope φ hφ
  let m := physicalTwoFlankCenter φ hφ r hr
  let a := physicalTwoFlankAmplitude φ hφ r hr K
  let v := (U t x-m t x)/a t x
  let b := physicalTwoFlankHalfJump φ hφ r hr t x/K
  let fp := deriv (flankReferenceProfile r₀ r₁) v
  have H := reverse_joint_flank_potential_material_error φ hφ ht x M c d r₀ r₁ speed hM hd hCen hL hR
  apply H.trans
  change |fp| * ((1+|v| * |deriv flankAmplitudeFloor b|)*(2*D 4+2*D 2+2*D 1)*M^(4/3+c-d)) ≤ _
  rcases le_or_gt |v| r₁ with hv|hv
  · have hs : |v| * |deriv flankAmplitudeFloor b| ≤ r₁*C :=
      mul_le_mul hv (by simpa only [iteratedDeriv_one] using hCf b) (abs_nonneg _) hr₁
    have hf : |fp| ≤ A := by simpa only [fp,iteratedDeriv_one] using hAf v
    have hP : (1+|v| * |deriv flankAmplitudeFloor b|)*(2*D 4+2*D 2+2*D 1)*M^(4/3+c-d) ≤
        (1+r₁*C)*(2*D 4+2*D 2+2*D 1)*M^(4/3+c-d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add (le_refl (1 : ℝ)) hs) hD') (Real.rpow_nonneg hM0.le _)
    exact (mul_le_mul hf hP (by positivity) hA).trans_eq (by dsimp only [B]; ring)
  · have H0 : fp = 0 := by
      simpa only [fp,iteratedDeriv_one] using
        flankReferenceProfile_derivative_zero_tail h₀ h₁ hv (n := 1) (by norm_num)
    rw [H0,abs_zero,zero_mul]
    exact mul_nonneg hB (Real.rpow_nonneg hM0.le _)



/-- 7441 W2 with the actual flank coefficients. Both error constants
are fixed before choosing the background or observation window. The signed frozen pressure
is a separate term, including on the flat tail of the weight. -/
theorem reverse_joint_flank_uniform_reference_errors {r₀ r₁ C_U : ℝ}
    (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁) (hU₀ : 0 ≤ C_U) (d : ℝ) (hd : 0 < d) :
    ∃ m₀ C₂ C₀ : ℝ, 1 ≤ m₀ ∧ 0 ≤ C₂ ∧ 0 ≤ C₀ ∧
      ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (M c : ℝ) (hM₀ : 1 ≤ M) (_ : m₀ ≤ M) (_ : 0 ≤ c)
        {t : ℝ} (_ : 0 < t) (x speed : ℝ),
      let r := M^(-1/3+d)
      let hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM₀) _
      let K := M^(1-c)
      let U := physicalKSHeightSlope φ hφ
      let m := physicalTwoFlankCenter φ hφ r hr
      let a := physicalTwoFlankAmplitude φ hφ r hr K
      let v := (U t x-m t x)/a t x
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
      let f := fun j => iteratedDeriv j (flankReferenceProfile r₀ r₁) v
      let J := fun j => iteratedDeriv j (U t) x/a t x
      let W₂ := f 1*J 2+f 2*(J 1)^2
      let W₄ := f 1*J 4+4*f 2*J 1*J 3+3*f 2*(J 2)^2+6*f 3*(J 1)^2*J 2+f 4*(J 1)^4
      let T₀ := W₄+W₂-w t x*deriv (U t) x+f 1*(J 4+J 2)
      let Tw := iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-
        deriv (w t*U t) x-deriv (fun τ => w τ x) t
      |U t x-speed| ≤ M →
      (∀ y, r⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |U t y-speed| ≤ M) →
      (∀ y, (-r)⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |U t y-speed| ≤ M) →
      (∀ n, 1 ≤ n → n ≤ 4 → |iteratedDeriv n (U t) x| ≤ C_U*M^(1+(n : ℝ)/3)) →
      |iteratedDeriv 2 (w t) x-W₂| ≤ C₂*M^(2/3+2*c-d) ∧
        |Tw-T₀| ≤ C₀*M^(4/3+4*c-d) := by
  obtain ⟨B,C,hB,hC,hjets⟩ :=
    reverse_joint_galilean_frozen_jets C_U r₁ hU₀ (h₀.trans h₁.le)
  obtain ⟨m₀,hm₀,hsmall⟩ := reference_parameter_threshold C d hC hd
  obtain ⟨Cmat,hCmat,hmat⟩ := reverse_joint_flank_material_uniform h₀ h₁
  have hD (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, 0 < j →
      |iteratedDeriv j (flankReferenceProfile r₀ r₁) x| ≤ A := by
    by_cases hj : 0 < j
    · obtain ⟨A,hA,h⟩ := flankReferenceProfile_positive_derivatives_bounded h₀ h₁ j hj
      exact ⟨A,hA,fun x _ => h x⟩
    · exact ⟨0,le_rfl,fun x h => (hj h).elim⟩
  choose D hD₀ hD' using hD
  let A := ∑ j ∈ Finset.Icc 1 (4 : ℕ), D j
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => hD₀ j
  let C₂ := 3*A*B*(B*C)
  let C₄ := 37*A*B^3*(B*C)
  have hc₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hc₄ : 0 ≤ C₄ := by dsimp [C₄]; positivity
  refine ⟨m₀,C₂,C₄+C₂+Cmat,hm₀,hc₂,by positivity,?_⟩
  intro φ hφ M c hM₀ hM hc t ht x speed
  dsimp only
  intro hcen hl hr' hu
  let r := M^(-1/3+d)
  let hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM₀) _
  let K := M^(1-c)
  let hk₀ : 0 < K := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM₀) _
  let k := M^(1/3+c)
  have hk : 0 < k := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM₀) _
  let U := physicalKSHeightSlope φ hφ
  let m := physicalTwoFlankCenter φ hφ r hr
  let a := physicalTwoFlankAmplitude φ hφ r hr K
  let v := fun y => (U t y-m t y)/a t y
  let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
  let f := fun j => iteratedDeriv j (flankReferenceProfile r₀ r₁) (v x)
  let J := fun j => iteratedDeriv j (U t) x/a t x
  let W₂ := f 1*J 2+f 2*(J 1)^2
  let W₄ := f 1*J 4+4*f 2*J 1*J 3+3*f 2*(J 2)^2+6*f 3*(J 1)^2*J 2+f 4*(J 1)^4
  let T₀ := W₄+W₂-w t x*deriv (U t) x+f 1*(J 4+J 2)
  let Tw := iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-
    deriv (w t*U t) x-deriv (fun τ => w τ x) t
  let S := iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-w t x*deriv (U t) x+f 1*(J 4+J 2)
  have hMS : |Tw-S| ≤ Cmat * M^(4/3+c-d) := by
    have H := hmat φ hφ ht x M c d speed hM₀ hd.le hcen hl hr'
    simpa only [Tw,S,f,J,v,U,m,a,w,iteratedDeriv_one,mul_div_assoc,← add_div] using H
  have hf (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 4) : |f j| ≤ A :=
    (hD' j (v x) hj).trans (Finset.single_le_sum (f := D) (fun j _ => hD₀ j)
      (Finset.mem_Icc.mpr ⟨hj,hj'⟩))
  have hscaled : |iteratedDeriv 2 (w t) x-W₂| ≤ C₂*M^(2/3+2*c-d) ∧
      |iteratedDeriv 4 (w t) x-W₄| ≤ C₄*M^(4/3+4*c-d) := by
    by_cases hv : |v x| ≤ r₁
    · have hJ' (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) :=
        hjets φ hφ M c d hM₀ hc hd.le (hsmall M hM) ht x speed hl hr' hv hu i hi hi'
      let ε := (B*C)*M^(-d)
      have hε : 0 ≤ ε := by dsimp [ε]; positivity
      have h' (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) :
          |iteratedDeriv i v x| ≤ B*k^i ∧ |J i| ≤ B*k^i ∧
          |iteratedDeriv i v x-J i| ≤ ε*k^i := by
        obtain ⟨p,q,z⟩ := hJ' i hi hi'
        exact ⟨p,q,z.trans_eq (by dsimp only [ε]; ring)⟩
      obtain ⟨h₂,h₄⟩ := physicalTwoFlankWeight_frozenSpatial_error φ hφ r hr hk₀ r₀ r₁ ht
        x k A B ε hk hA hB hε hf h'
      obtain ⟨H₂,H₄,_,_⟩ := reference_parameter_error_scales M c d (B*C) hM₀ hc (by positivity)
      exact ⟨h₂.trans_eq (by dsimp only [C₂]; rw [mul_assoc, H₂]; ring),
        h₄.trans_eq (by dsimp only [C₄]; rw [mul_assoc, H₄]; ring)⟩
    · have htail := physicalTwoFlankWeight_flat_tail φ hφ r hr hk₀ h₀ h₁ ht x (lt_of_not_ge hv)
      have hz (i : ℕ) (hi : 0 < i) : f i = 0 :=
        flankReferenceProfile_derivative_zero_tail h₀ h₁ (lt_of_not_ge hv) hi
      have e₂ := htail.2.2 2 (by norm_num)
      have e₄ := htail.2.2 4 (by norm_num)
      change iteratedDeriv 2 (w t) x = 0 at e₂
      change iteratedDeriv 4 (w t) x = 0 at e₄
      simp only [W₂,W₄,e₂,e₄,hz 1 (by norm_num),hz 2 (by norm_num),hz 3 (by norm_num),
        hz 4 (by norm_num),zero_mul, mul_zero,add_zero,sub_zero,abs_zero]
      exact ⟨by positivity,by positivity⟩
  have es : Tw-T₀ = ((Tw-S)+(iteratedDeriv 2 (w t) x-W₂))+
      (iteratedDeriv 4 (w t) x-W₄) := by dsimp [T₀,S]; ring
  obtain ⟨_,_,p₂,pm⟩ := reference_parameter_error_scales M c d C hM₀ hc (zero_le_one.trans hC)
  change |iteratedDeriv 2 (w t) x-W₂| ≤ _ ∧ |Tw-T₀| ≤ _
  refine ⟨hscaled.1,?_⟩
  rw [es]
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (hMS.trans (mul_le_mul_of_nonneg_left pm hCmat))
      (hscaled.1.trans (mul_le_mul_of_nonneg_left p₂ hc₂)))) hscaled.2) |>.trans_eq (by ring)



end KS.Stability


