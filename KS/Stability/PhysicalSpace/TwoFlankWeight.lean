import KS.Stability.Estimates.TrueFlankKernel
import KS.Stability.Flanks.FlankReferenceProfile
import KS.Stability.JointWalls.JointReferenceWeight

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

noncomputable def physicalTwoFlankCenter (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r) (t x : ℝ) : ℝ :=
  (physicalKSFlankSample φ hφ
      (centeredLinearizedHeightKernel (physicalFlankKernel r hr.ne') x) t +
    physicalKSFlankSample φ hφ
      (centeredLinearizedHeightKernel (physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')) x) t)/2

noncomputable def physicalTwoFlankHalfJump (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r) (t x : ℝ) : ℝ :=
  (physicalKSFlankSample φ hφ
      (centeredLinearizedHeightKernel (physicalFlankKernel r hr.ne') x) t -
    physicalKSFlankSample φ hφ
      (centeredLinearizedHeightKernel (physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')) x) t)/2

noncomputable def physicalTwoFlankAmplitude (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r) (K t x : ℝ) : ℝ :=
  K*flankAmplitudeFloor (physicalTwoFlankHalfJump φ hφ r hr t x / K)

noncomputable def physicalTwoFlankWeight (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    (K r₀ r₁ t x : ℝ) : ℝ :=
  flankReferenceProfile r₀ r₁ ((physicalKSHeightSlope φ hφ t x -
    physicalTwoFlankCenter φ hφ r hr t x) / physicalTwoFlankAmplitude φ hφ r hr K t x)

theorem physicalTwoFlankAmplitude_ge (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) (t x : ℝ) :
    K ≤ physicalTwoFlankAmplitude φ hφ r hr K t x := by
  unfold physicalTwoFlankAmplitude
  exact (mul_le_mul_of_nonneg_left (flankAmplitudeFloor_ge_one _) hK.le).trans_eq' (mul_one K)

theorem physicalTwoFlankWeight_bounds (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    (K : ℝ) {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁)
    (hR : 0 < 1-3*r₁^4/20) (t x : ℝ) :
    0 < min (1-3*r₁^4/20) (17/20) ∧
      min (1-3*r₁^4/20) (17/20) ≤ physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t x ∧
      physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t x ≤ 1 :=
  flankReferenceProfile_bounds h₀ h₁ hR _

theorem physicalTwoFlankWeight_space_contDiff (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) (r₀ r₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 3 (physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t) := by
  let l := physicalFlankKernel r hr.ne'
  let r' := physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')
  have hl := (physicalKSFlankSample_spatial_jets φ hφ l
    (physicalFlankKernel_spec r hr.ne').1 ht 0).1.of_le (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by decide)
  have hr' := (physicalKSFlankSample_spatial_jets φ hφ r'
    (physicalFlankKernel_spec (-r) (neg_ne_zero.mpr hr.ne')).1 ht 0).1.of_le
      (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by decide)
  have hm : ContDiff ℝ 3 (physicalTwoFlankCenter φ hφ r hr t) := (hl.add hr').div_const 2
  have hb : ContDiff ℝ 3 (physicalTwoFlankHalfJump φ hφ r hr t) := (hl.sub hr').div_const 2
  have ha : ContDiff ℝ 3 (physicalTwoFlankAmplitude φ hφ r hr K t) :=
    contDiff_const.mul ((flankAmplitudeFloor_contDiff.of_le
      (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by decide)).comp (hb.div_const K))
  have hU : ContDiff ℝ 3 (physicalKSHeightSlope φ hφ t) := by
    have H := (globalHeightRepresentativeTime_spatial_and_timePDE φ hφ t ht).1
    have H' : ContDiff ℝ 3 (deriv (fun x => globalHeightRepresentativeTime φ hφ t x)) := H.deriv'
    change ContDiff ℝ 3 (fun x => 2*(iteratedDeriv 1 (fun y => globalHeightRepresentativeTime φ hφ t y) x).re)
    simp only [iteratedDeriv_one]
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp H')
  exact ((flankReferenceProfile_contDiff r₀ r₁).of_le
    (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by decide)).comp
      ((hU.sub hm).div ha (fun y => (lt_of_lt_of_le hK
        (physicalTwoFlankAmplitude_ge φ hφ r hr hK t y)).ne'))

/-- The temporal regularity of both parameters comes from the actual
weak KS time equation applied to the two centered kernels. -/
theorem physicalTwoFlankWeight_time_differentiable (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) (r₀ r₁ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ)
    (hU : DifferentiableAt ℝ (fun τ => physicalKSHeightSlope φ hφ τ x) t) :
    DifferentiableAt ℝ (fun τ => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ τ x) t := by
  let l := centeredLinearizedHeightKernel (physicalFlankKernel r hr.ne') x
  let r' := centeredLinearizedHeightKernel (physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')) x
  obtain ⟨hm,ha,_⟩ := physicalKSFlank_parameters_time_deriv φ hφ l r' K hK
    flankAmplitudeFloor (flankAmplitudeFloor_contDiff.differentiable (by simp))
    flankAmplitudeFloor_ge_one ht
  have hm' : DifferentiableAt ℝ (fun τ => physicalTwoFlankCenter φ hφ r hr τ x) t := hm.differentiableAt
  have ha' : DifferentiableAt ℝ (fun τ => physicalTwoFlankAmplitude φ hφ r hr K τ x) t := by
    simpa [physicalTwoFlankAmplitude,physicalTwoFlankHalfJump,l,r',div_div, mul_assoc] using
      ha.differentiableAt
  exact ((flankReferenceProfile_contDiff r₀ r₁).differentiable (by simp) _).comp t
    ((hU.sub hm').div ha' (lt_of_lt_of_le hK (physicalTwoFlankAmplitude_ge φ hφ r hr hK t x)).ne')

/-- The actual two flank weight enters the same joint energy with the
original pressure counted once. The only time regularity input not
provided by the flank equation is the slope at the observation point. -/
theorem physicalTwoFlankWeight_joint_coefficients (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁)
    (hR : 0 < 1-3*r₁^4/20) {t : ℝ} (ht : 0 < t) (x : ℝ)
    (B : ℝ → ℝ → ℝ) (hb : Differentiable ℝ (B t))
    (hb₂ : DifferentiableAt ℝ (deriv (B t)) x)
    (hbₜ : DifferentiableAt ℝ (fun τ => B τ x) t)
    (hU : DifferentiableAt ℝ (fun τ => physicalKSHeightSlope φ hφ τ x) t) :
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
    let U := physicalKSHeightSlope φ hφ
    let b₀ := fun τ y => -(Real.log (w τ y))/2
    let C := fun τ y => B τ y+b₀ τ y
    let A := deriv (B t)
    let A₀ := deriv (b₀ t)
    let m := deriv (U t) x/2-(deriv (fun τ => B τ x) t+U t x*A x)
    Real.exp (-C t x) = Real.sqrt (w t x)*Real.exp (-B t x) ∧
    deriv (C t) x = A x+A₀ x ∧
    deriv (deriv (C t)) x = deriv A x+deriv A₀ x ∧
    deriv (U t) x/2-(deriv (fun τ => C τ x) t+U t x*deriv (C t) x) =
      m+(deriv (fun τ => Real.log (w τ x)) t+U t x*deriv (fun y => Real.log (w t y)) x)/2 := by
  dsimp only
  refine joint_reference_weight_coefficients _ _ _ _ _ ?_ hb hb₂ hbₜ ?_ ?_
  · intro y
    obtain ⟨hl,hm,_⟩ := physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hR t y
    exact lt_of_lt_of_le hl hm
  · exact (physicalTwoFlankWeight_space_contDiff φ hφ r hr hK r₀ r₁ ht).of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  · exact physicalTwoFlankWeight_time_differentiable φ hφ r hr hK r₀ r₁ ht x hU


end KS.Stability
