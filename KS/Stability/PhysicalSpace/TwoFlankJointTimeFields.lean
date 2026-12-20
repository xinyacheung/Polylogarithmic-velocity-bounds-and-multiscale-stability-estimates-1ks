import KS.Stability.PhysicalSpace.FlankJointFields

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- The actual weight and its actual temporal derivative are joint
continuous on a positive physical rectangle. This is the time
coefficient required by the weighted trace before Fubini. -/
theorem physicalTwoFlankWeight_joint_time_field (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) (r₀ r₁ : ℝ)
    {a c l u : ℝ} (ha : 0 < a) (hac : a ≤ c) (hlu : l ≤ u) :
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
    let D := Icc a c ×ˢ Icc l u
    ContinuousOn (Function.uncurry w) D ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => w s p.2) p.1) D := by
  dsimp only
  let D := Icc a c ×ˢ Icc l u
  let U := physicalKSHeightSlope φ hφ
  let L := fun t x => physicalKSFlankSample φ hφ
    (centeredLinearizedHeightKernel (physicalFlankKernel r hr.ne') x) t
  let R := fun t x => physicalKSFlankSample φ hφ
    (centeredLinearizedHeightKernel (physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')) x) t
  let Ud := fun p : ℝ × ℝ => deriv (fun s => U s p.2) p.1
  let Ld := fun p : ℝ × ℝ => deriv (fun s => L s p.2) p.1
  let Rd := fun p : ℝ × ℝ => deriv (fun s => R s p.2) p.1
  let m := physicalTwoFlankCenter φ hφ r hr
  let b := fun t x => physicalTwoFlankHalfJump φ hφ r hr t x/K
  let A := physicalTwoFlankAmplitude φ hφ r hr K
  let v := fun t x => (U t x-m t x)/A t x
  let f := flankReferenceProfile r₀ r₁
  let ad := fun p : ℝ × ℝ => K*(deriv flankAmplitudeFloor (b p.1 p.2)*
    ((Ld p-Rd p)/2/K))
  have hD : D ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
    fun p hp => ⟨ha.trans_le hp.1.1,mem_univ _⟩
  have hU : ContinuousOn (Function.uncurry U) D :=
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ 1 (by norm_num)))).mono hD
  have hUd : ContinuousOn Ud D := by
    let G := fun n (p : ℝ × ℝ) => iteratedDeriv n
      (fun y => globalHeightRepresentativeTime φ hφ p.1 y) p.2
    have hc (j : ℕ) (hj : j ≤ 4) :
        ContinuousOn (G j) D :=
      (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ j hj).mono hD
    have hc₅ : ContinuousOn (G 5) D :=
      (continuousOn_globalHeight_fifthSpatialDerivative φ hφ).1.mono hD
    have hR : ContinuousOn (fun p => -2*G 1 p*G 2 p-G 3 p-G 5 p) D :=
      (((continuousOn_const.mul (hc 1 (by norm_num))).mul (hc 2 (by norm_num))).sub
        (hc 3 (by norm_num))).sub hc₅
    exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hR)).congr
      (fun p hp => (hasDerivAt_physicalKSHeightSlope_time φ hφ (ha.trans_le hp.1.1) p.2).deriv)
  obtain ⟨hL,hLd⟩ := physicalFlank_joint_fields_on_rect φ hφ r hr.ne' ha hac hlu
  obtain ⟨hR,hRd⟩ := physicalFlank_joint_fields_on_rect φ hφ (-r) (neg_ne_zero.mpr hr.ne') ha hac hlu
  have hL₀ : ContinuousOn (Function.uncurry L) D := by
    change ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2) D
    simpa only [iteratedDeriv_zero,L,D] using hL 0
  have hR₀ : ContinuousOn (Function.uncurry R) D := by
    change ContinuousOn (fun p : ℝ × ℝ => R p.1 p.2) D
    simpa only [iteratedDeriv_zero,R,D] using hR 0
  have hm : ContinuousOn (Function.uncurry m) D := (hL₀.add hR₀).div_const 2
  have hb : ContinuousOn (Function.uncurry b) D := ((hL₀.sub hR₀).div_const 2).div_const K
  have hA : ContinuousOn (Function.uncurry A) D :=
    continuousOn_const.mul (flankAmplitudeFloor_contDiff.continuous.comp_continuousOn hb)
  have hA0 (p : ℝ × ℝ) : A p.1 p.2 ≠ 0 :=
    (lt_of_lt_of_le hK (physicalTwoFlankAmplitude_ge φ hφ r hr hK p.1 p.2)).ne'
  have hv : ContinuousOn (Function.uncurry v) D := (hU.sub hm).div hA (fun p _ => hA0 p)
  refine ⟨(flankReferenceProfile_contDiff r₀ r₁).continuous.comp_continuousOn hv,?_⟩
  have hLdf : ContinuousOn Ld D := hLd
  have hRdf : ContinuousOn Rd D := hRd
  have had : ContinuousOn ad D :=
    continuousOn_const.mul ((flankAmplitudeFloor_contDiff.continuous_deriv (by simp)).comp_continuousOn hb |>.mul
      (((hLdf.sub hRdf).div_const 2).div_const K))
  let G := fun p : ℝ × ℝ => deriv f (v p.1 p.2)*
    (((Ud p-(Ld p+Rd p)/2)*A p.1 p.2-(U p.1 p.2-m p.1 p.2)*ad p)/(A p.1 p.2)^2)
  have hG : ContinuousOn G D :=
    ((flankReferenceProfile_contDiff r₀ r₁).continuous_deriv (by simp)).comp_continuousOn hv |>.mul
      ((((hUd.sub ((hLdf.add hRdf).div_const 2)).mul hA).sub ((hU.sub hm).mul had)).div
        (hA.pow 2) (fun p _ => pow_ne_zero 2 (hA0 p)))
  apply hG.congr
  intro p hp
  have ht := ha.trans_le hp.1.1
  have hu : HasDerivAt (fun s => U s p.2) (Ud p) p.1 :=
    (hasDerivAt_physicalKSHeightSlope_time φ hφ ht p.2).differentiableAt.hasDerivAt
  have hl : HasDerivAt (fun s => L s p.2) (Ld p) p.1 :=
    (physicalKSFlankSample_centered_time_deriv φ hφ _ p.2 ht).differentiableAt.hasDerivAt
  have hr' : HasDerivAt (fun s => R s p.2) (Rd p) p.1 :=
    (physicalKSFlankSample_centered_time_deriv φ hφ _ p.2 ht).differentiableAt.hasDerivAt
  have hm' : HasDerivAt (fun s => m s p.2) ((Ld p+Rd p)/2) p.1 :=
    (hl.fun_add hr').div_const 2
  have hb' : HasDerivAt (fun s => b s p.2) ((Ld p-Rd p)/2/K) p.1 :=
    ((hl.fun_sub hr').div_const 2).div_const K
  have hAf := (flankAmplitudeFloor_contDiff.differentiable (by simp) (b p.1 p.2)).hasDerivAt
  have ha' : HasDerivAt (fun s => A s p.2) (ad p) p.1 := by
    simpa only [Function.comp_apply,A,physicalTwoFlankAmplitude,ad,b] using (hAf.comp p.1 hb').const_mul K
  have hf := ((flankReferenceProfile_contDiff r₀ r₁).differentiable (by simp) (v p.1 p.2)).hasDerivAt
  exact (hf.comp p.1 ((hu.fun_sub hm').fun_div ha' (hA0 p))).deriv


end KS.Stability
