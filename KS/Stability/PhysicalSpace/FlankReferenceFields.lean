import KS.Stability.PhysicalSpace.FlankActualReferenceErrors
import KS.Stability.PhysicalSpace.TwoFlankJointTimeFields

open Set
open scoped NNReal ContDiff Topology

namespace KS.Stability

structure PhysicalFlankReferenceCoefficients where
  velocity : ℝ → ℝ
  spatialError : ℝ → ℝ
  pressureError : ℝ → ℝ

/-- The two frozen-reference errors used on a complete clamped cell.
Keep this definition opaque in downstream integral elaboration. -/
noncomputable def physicalFlankReferenceCoefficients (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    (K r₀ r₁ t : ℝ) : PhysicalFlankReferenceCoefficients :=
  let U := physicalKSHeightSlope φ hφ
  let m := physicalTwoFlankCenter φ hφ r hr
  let a := physicalTwoFlankAmplitude φ hφ r hr K
  let v := fun x => (U t x-m t x)/a t x
  let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
  let f := fun j x => iteratedDeriv j (flankReferenceProfile r₀ r₁) (v x)
  let J := fun j x => iteratedDeriv j (U t) x/a t x
  let F₂ := fun x => f 1 x*J 2 x+f 2 x*(J 1 x)^2
  let F₄ := fun x => f 1 x*J 4 x+4*f 2 x*J 1 x*J 3 x+
    3*f 2 x*(J 2 x)^2+6*f 3 x*(J 1 x)^2*J 2 x+f 4 x*(J 1 x)^4
  let T₀ := fun x => F₄ x+F₂ x-w t x*deriv (U t) x+f 1 x*(J 4 x+J 2 x)
  let Tw := fun x => iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-
    deriv (w t*U t) x-deriv (fun τ => w τ x) t
  ⟨U t, fun x => iteratedDeriv 2 (w t) x-F₂ x, fun x => Tw x-T₀ x⟩

theorem physicalFlankReferenceCoefficients_error_bounds (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {r₀ r₁ C_U : ℝ}
    (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁) (hU₀ : 0 ≤ C_U) (d : ℝ) (hd : 0 < d) :
    ∃ m₀ C₂ C₀ : ℝ, 1 ≤ m₀ ∧ 0 ≤ C₂ ∧ 0 ≤ C₀ ∧
      ∀ (M c : ℝ) (hM₀ : 1 ≤ M) (_ : m₀ ≤ M) (_ : 0 ≤ c) {t : ℝ} (_ : 0 < t) (x : ℝ),
      let r := M^(-1/3+d)
      let hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM₀) _
      let C := physicalFlankReferenceCoefficients φ hφ r hr (M^(1-c)) r₀ r₁ t
      |C.velocity x| ≤ M →
      (∀ y, r⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |C.velocity y| ≤ M) →
      (∀ y, (-r)⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |C.velocity y| ≤ M) →
      (∀ n, 1 ≤ n → n ≤ 4 → |iteratedDeriv n C.velocity x| ≤ C_U*M^(1+(n : ℝ)/3)) →
      |C.spatialError x| ≤ C₂*M^(2/3+2*c-d) ∧ |C.pressureError x| ≤ C₀*M^(4/3+4*c-d) := by
  obtain ⟨m₀,C₂,C₀,hm₀,hC₂,hC₀,hB⟩ :=
    physicalTwoFlank_actual_reference_errors φ hφ h₀ h₁ hU₀ d hd
  refine ⟨m₀,C₂,C₀,hm₀,hC₂,hC₀,fun M c hM₀ hM hc t ht x hcen hl hr' hu => ?_⟩
  exact hB M c hM₀ hM hc ht x hcen hl hr' hu



/-- For each fixed physical time both residuals are continuous on a
complete compact cell, including the material coefficient. -/
theorem physicalFlankReferenceCoefficients_continuousOn (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) (r₀ r₁ : ℝ) {t : ℝ} (ht : 0 < t)
    {l u : ℝ} (hlu : l ≤ u) :
    let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
    ContinuousOn C.spatialError (Icc l u) ∧ ContinuousOn C.pressureError (Icc l u) := by
  let U := physicalKSHeightSlope φ hφ
  let m := physicalTwoFlankCenter φ hφ r hr
  let a := physicalTwoFlankAmplitude φ hφ r hr K
  let v := fun x => (U t x-m t x)/a t x
  let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
  let f := fun j x => iteratedDeriv j (flankReferenceProfile r₀ r₁) (v x)
  let J := fun j x => iteratedDeriv j (U t) x/a t x
  let F₂ := fun x => f 1 x*J 2 x+f 2 x*(J 1 x)^2
  let F₄ := fun x => f 1 x*J 4 x+4*f 2 x*J 1 x*J 3 x+
    3*f 2 x*(J 2 x)^2+6*f 3 x*(J 1 x)^2*J 2 x+f 4 x*(J 1 x)^4
  let T₀ := fun x => F₄ x+F₂ x-w t x*deriv (U t) x+f 1 x*(J 4 x+J 2 x)
  let Tw := fun x => iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-
    deriv (w t*U t) x-deriv (fun τ => w τ x) t
  let e₂ := fun x => iteratedDeriv 2 (w t) x-F₂ x
  let e₀ := fun x => Tw x-T₀ x
  have hU : ContDiff ℝ 4 (U t) := physicalKSHeightSlope_space_contDiff_four φ hφ ht
  have hw : ContDiff ℝ 4 (w t) := physicalTwoFlankWeight_space_contDiff_four φ hφ r hr hK r₀ r₁ ht
  let ρL := physicalFlankKernel r hr.ne'
  let ρR := physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')
  have hLc := (physicalKSFlankSample_spatial_jets φ hφ ρL
    (physicalFlankKernel_spec r hr.ne').1 ht 0).1.continuous
  have hRc := (physicalKSFlankSample_spatial_jets φ hφ ρR
    (physicalFlankKernel_spec (-r) (neg_ne_zero.mpr hr.ne')).1 ht 0).1.continuous
  have hm : Continuous (m t) := (hLc.add hRc).div_const 2
  have hab : Continuous (fun x => physicalTwoFlankHalfJump φ hφ r hr t x/K) :=
    ((hLc.sub hRc).div_const 2).div_const K
  have ha : Continuous (a t) := continuous_const.mul (flankAmplitudeFloor_contDiff.continuous.comp hab)
  have hap (x : ℝ) : a t x ≠ 0 :=
    (hK.trans_le (physicalTwoFlankAmplitude_ge φ hφ r hr hK t x)).ne'
  have hv : Continuous v := (hU.continuous.sub hm).div ha hap
  have hgc (j : ℕ) : Continuous (f j) :=
    ((flankReferenceProfile_contDiff r₀ r₁).continuous_iteratedDeriv j (by simp)).comp hv
  have hJ (j : ℕ) (hj : j ≤ 4) : Continuous (J j) :=
    (hU.continuous_iteratedDeriv j (by exact_mod_cast hj)).div ha hap
  have h₂ : Continuous F₂ :=
    ((hgc 1).mul (hJ 2 (by decide))).add
      ((hgc 2).mul ((hJ 1 (by decide)).pow 2))
  have h₄ : Continuous F₄ := by
    dsimp only [F₄]
    exact (((((hgc 1).mul (hJ 4 (by decide))).add
      (((continuous_const.mul (hgc 2)).mul (hJ 1 (by decide))).mul (hJ 3 (by decide)))).add
      ((continuous_const.mul (hgc 2)).mul ((hJ 2 (by decide)).pow 2))).add
      (((continuous_const.mul (hgc 3)).mul ((hJ 1 (by decide)).pow 2)).mul (hJ 2 (by decide)))).add
      ((hgc 4).mul ((hJ 1 (by decide)).pow 4))
  have hU₁ : Continuous (deriv (U t)) := hU.continuous_deriv (by decide)
  have hT₀ : Continuous T₀ :=
    ((h₄.add h₂).sub (hw.continuous.mul hU₁)).add
      ((hgc 1).mul ((hJ 4 (by decide)).add (hJ 2 (by decide))))
  let timeCoefficient : ℝ × ℝ → ℝ := fun p => deriv (fun s => w s p.2) p.1
  let embed : ℝ → ℝ × ℝ := fun x => (t,x)
  have hwt : ContinuousOn timeCoefficient (Icc t t ×ˢ Icc l u) :=
    (physicalTwoFlankWeight_joint_time_field φ hφ r hr hK r₀ r₁ ht (le_refl t) hlu).2
  have hembed : ContinuousOn embed (Icc l u) := continuous_const.prodMk continuous_id |>.continuousOn
  have hmap : MapsTo embed (Icc l u) (Icc t t ×ˢ Icc l u) :=
    fun x hx => ⟨mem_Icc.mpr ⟨le_rfl,le_rfl⟩,hx⟩
  have hwt' : ContinuousOn (timeCoefficient ∘ embed) (Icc l u) := hwt.comp hembed hmap
  have hw₂ : Continuous (iteratedDeriv 2 (w t)) := hw.continuous_iteratedDeriv 2 (by decide)
  have hw₄ : Continuous (iteratedDeriv 4 (w t)) := hw.continuous_iteratedDeriv 4 (by decide)
  have hprod : Continuous (deriv (w t*U t)) := (hw.mul hU).continuous_deriv (by decide)
  have he₂ : ContinuousOn e₂ (Icc l u) := (hw₂.sub h₂).continuousOn
  have he₀ : ContinuousOn e₀ (Icc l u) :=
    ((((hw₄.add hw₂).sub hprod).continuousOn).sub hwt').sub hT₀.continuousOn
  exact ⟨he₂,he₀⟩



end KS.Stability
