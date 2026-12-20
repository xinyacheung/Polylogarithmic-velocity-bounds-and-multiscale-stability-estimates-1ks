import KS.Stability.PhysicalSpace.FlankActualCoefficients

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- At fixed spatial center the true sampling rate is continuous
through the closed positive-time trace. -/
theorem physicalKSFlankSample_contDiffOn_time (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (ψ : Schwartz) :
    ContDiffOn ℝ 1 (physicalKSFlankSample φ hφ ψ) (Ioi 0) := by
  let V := fun t => h1D1 (globalHeightTimeExtend φ hφ t)
  let U := physicalKSHeightSlope φ hφ
  have hcV : Continuous V := h1D1.continuous.comp (globalHeightTimeExtend φ hφ).continuous
  let ℓ := schwartzLinear 0 ψ
  let p := SchwartzMap.derivCLM ℂ ℂ ψ
  let D := fun t => 2*(schwartzTestL2 ℓ (V t)).re+2*(schwartzTestL1 p (productL1 (V t) (V t))).re
  have hD : Continuous D := by
    exact (continuous_const.mul (Complex.continuous_re.comp ((schwartzTestL2 ℓ).continuous.comp hcV))).add
      (continuous_const.mul (Complex.continuous_re.comp ((schwartzTestL1 p).continuous.comp
        ((productL1.continuous.comp hcV).clm_apply hcV))))
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (physicalKSFlankSample φ hφ ψ) (D t) t := by
    have H := hasDerivAt_physicalKSHeightSlope_test φ hφ ψ ht
    have hI := integrable_schwartz_mul_L2 ℓ (V t)
    have hJ := integrable_schwartz_mul_L1 p (productL1 (V t) (V t))
    have hIeq :
        (fun x => (ℓ x).re*U t x) =ᵐ[volume] fun x => 2*(ℓ x*V t x).re := by
      filter_upwards [physicalKSHeightSlope_eq_twice_global_ae φ hφ ht] with x hx
      change U t x = 2*(V t x).re ∧ (V t x).im = 0 at hx
      rw [Complex.mul_re,hx.1,hx.2]
      ring
    have hJeq :
        (fun x => (p x).re*(U t x)^2) =ᵐ[volume] fun x => 4*(p x*productL1 (V t) (V t) x).re := by
      filter_upwards [physicalKSHeightSlope_eq_twice_global_ae φ hφ ht,coeFn_productL1 (V t) (V t)]
        with x hx hy
      change U t x = 2*(V t x).re ∧ (V t x).im = 0 at hx
      rw [hy,Complex.mul_re,Complex.mul_re,Complex.mul_im,hx.1,hx.2]
      ring
    apply H.congr_deriv
    change (∫ x, (ℓ x).re*U t x)+(∫ x, (p x).re*(U t x)^2)/2 = D t
    have hReI : (∫ x, (ℓ x*V t x).re) = (∫ x, ℓ x*V t x).re := integral_re hI
    have hReJ : (∫ x, (p x*productL1 (V t) (V t) x).re) =
        (∫ x, p x*productL1 (V t) (V t) x).re := integral_re hJ
    rw [integral_congr_ae hIeq,integral_congr_ae hJeq,integral_const_mul,integral_const_mul,
      hReI,hReJ]
    dsimp only [D]
    rw [schwartzTestL2_apply,schwartzTestL1_apply]
    ring
  refine (contDiffOn_one_iff_derivWithin (isOpen_Ioi.uniqueDiffOn)).mpr ⟨?_,?_⟩
  · exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · exact hD.continuousOn.congr (fun t ht =>
      (hd t ht).hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffOn t ht))

theorem physicalKSHeightSlope_contDiffOn_time (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (x : ℝ) :
    ContDiffOn ℝ 1 (fun t => physicalKSHeightSlope φ hφ t x) (Ioi 0) := by
  let G := fun n (p : ℝ × ℝ) => iteratedDeriv n
    (fun y => globalHeightRepresentativeTime φ hφ p.1 y) p.2
  have hc (j : ℕ) (hj : j ≤ 4) :
      ContinuousOn (G j) (Ioi 0 ×ˢ (univ : Set ℝ)) :=
    continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ j hj
  have hc₅ : ContinuousOn (G 5) (Ioi 0 ×ˢ (univ : Set ℝ)) :=
    (continuousOn_globalHeight_fifthSpatialDerivative φ hφ).1
  let R := fun p : ℝ × ℝ => -2*G 1 p*G 2 p-G 3 p-G 5 p
  have hR : ContinuousOn R (Ioi 0 ×ˢ (univ : Set ℝ)) :=
    (((continuousOn_const.mul (hc 1 (by norm_num))).mul (hc 2 (by norm_num))).sub
      (hc 3 (by norm_num))).sub hc₅
  have hslice : ContinuousOn (fun t : ℝ => R (t,x)) (Ioi 0) := by
    have H : Continuous (fun t : ℝ => (t,x)) := continuous_id.prodMk continuous_const
    exact hR.comp H.continuousOn (fun t ht => ⟨ht,mem_univ x⟩)
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun s => physicalKSHeightSlope φ hφ s x) (2*(R (t,x)).re) (Ioi 0) t :=
    (hasDerivAt_physicalKSHeightSlope_time φ hφ ht x).hasDerivWithinAt
  refine (contDiffOn_one_iff_derivWithin (isOpen_Ioi.uniqueDiffOn)).mpr ⟨?_,?_⟩
  · exact fun t ht => (he t ht).differentiableWithinAt
  · exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hslice)).congr
      (fun t ht => (he t ht).derivWithin (isOpen_Ioi.uniqueDiffOn t ht))

/-- The actual weight has a continuous time derivative on every
positive physical time interval, so it can multiply the same weak
energy trace at its two true endpoints. -/
theorem physicalTwoFlankWeight_contDiffOn_time (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) (r₀ r₁ x : ℝ) :
    ContDiffOn ℝ 1 (fun t => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t x) (Ioi 0) := by
  let l := centeredLinearizedHeightKernel (physicalFlankKernel r hr.ne') x
  let r' := centeredLinearizedHeightKernel (physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')) x
  have hl := physicalKSFlankSample_contDiffOn_time φ hφ l
  have hr' := physicalKSFlankSample_contDiffOn_time φ hφ r'
  have hm : ContDiffOn ℝ 1 (fun t => physicalTwoFlankCenter φ hφ r hr t x) (Ioi 0) :=
    (hl.add hr').div_const 2
  have hb : ContDiffOn ℝ 1 (fun t => physicalTwoFlankHalfJump φ hφ r hr t x) (Ioi 0) :=
    (hl.sub hr').div_const 2
  have ha : ContDiffOn ℝ 1 (fun t => physicalTwoFlankAmplitude φ hφ r hr K t x) (Ioi 0) :=
    contDiffOn_const.mul ((flankAmplitudeFloor_contDiff.of_le
      (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by decide)).comp_contDiffOn (hb.div_const K))
  exact ((flankReferenceProfile_contDiff r₀ r₁).of_le
    (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by decide)).comp_contDiffOn
      (((physicalKSHeightSlope_contDiffOn_time φ hφ x).sub hm).div ha
        (fun t _ => (lt_of_lt_of_le hK (physicalTwoFlankAmplitude_ge φ hφ r hr hK t x)).ne'))


end KS.Stability
