import KS.Stability.Estimates.NaturalMildFirstDerivativeAmplitude
import KS.Stability.Estimates.NaturalStaggeredDerivativeStep
import KS.Stability.PhysicalSpace.HeightLaw
import Mathlib.MeasureTheory.Measure.OpenPos

open Filter MeasureTheory Set
open scoped NNReal BoundedContinuousFunction

namespace KS.Stability

/-- At one natural past age, the slope derivative of the actual W34
height has a universal physical bound. The input is a bound on the
physical velocity on the whole preceding strip. -/
theorem physicalKS_first_derivative_natural_age :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ₀ : H1)
      (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀)
      (a T : ℝ≥0) (_ha : 0 < a) (_haT : a ≤ T)
      (t : Icc (a : ℝ) (T : ℝ)) (M : ℝ) (_ : 1 ≤ M)
      (_ : (t : ℝ) - (a : ℝ) = M^(-(4/3) : ℝ)),
      (∀ s ∈ Icc (a : ℝ) (t : ℝ), ∀ x, |physicalKSHeightSlope φ₀ hφ s x| ≤ M) →
      ∀ x, |deriv (physicalKSHeightSlope φ₀ hφ t) x| ≤ C*M^(4/3 : ℝ) := by
  obtain ⟨C,hC,H⟩ := unweighted_mild_first_derivative_amplitude
  refine ⟨6*C, by positivity, ?_⟩
  intro φ₀ hφ a T ha haT t M hM hAge hAmp
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hLag : 0 < (t : ℝ)-(a : ℝ) := hAge ▸ Real.rpow_pos_of_pos hM₀ _
  have hLag₁ : (t : ℝ)-(a : ℝ) ≤ 1 := by
    rw [hAge]
    exact Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)
  let Φ := globalHeightRestriction T (globalHeight φ₀ hφ)
  let u := heightSlopeTrajectory T Φ
  let U := mildH2TrajectoryFrom 0 a T ha (h1D1 φ₀) u
  let W := fun s x : ℝ => globalHeightRepresentativeTime φ₀ hφ s x
  have hWP := globalHeight_schwartzIntegral φ₀ hφ T
  have hu := heightSlope_mild_of_schwartzIntegral T φ₀ Φ hWP
  have hTail (s : Icc (a : ℝ) (T : ℝ)) :
      iteratedDeriv 1 (W s) = (h2Representative0 (U s) : ℝ → ℂ) := by
    have hs := congrArg (fun f : ℝ →ᵇ ℂ => (f : ℝ → ℂ))
      (globalHeightRepresentativeTime_restriction_apply φ₀ hφ T (includeTimeIntervalFrom a T s))
    unfold W
    change (fun x => globalHeightRepresentativeTime φ₀ hφ (s : ℝ) x) =
        (h1Representative (Φ (includeTimeIntervalFrom a T s)) : ℝ → ℂ) at hs
    rw [hs]
    exact funext fun x => ((heightRepresentative_spatialDerivatives_on_tail a T ha haT φ₀ Φ hWP s).2 x).1
  have hIm (s : Icc (a : ℝ) (T : ℝ)) (x : ℝ) :
      (h2Representative0 (U s) x).im = 0 := by
    have hx : ∀ y, (W s y).im = 0 := by
      intro y
      have hy := congrArg Complex.im (globalHeightRepresentativeTime_star_fixed φ₀ hφ s y)
      change -(W s y).im = (W s y).im at hy
      linarith
    have hd : HasDerivAt (W s) (h2Representative0 (U s) x) x := by
      have hh := ((globalHeightRepresentativeTime_spatial_and_timePDE φ₀ hφ s
        (lt_of_lt_of_le ha s.property.1)).1.differentiable (by norm_num) x).hasDerivAt
      change HasDerivAt (W s) (deriv (W s) x) x at hh
      rw [← iteratedDeriv_one, hTail s] at hh
      exact hh
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd).unique
      ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hx))
  have hPhysical (s : Icc (a : ℝ) (T : ℝ)) :
      physicalKSHeightSlope φ₀ hφ s = fun x => 2 * (h2Representative0 (U s) x).re := by
    funext x
    change 2 * (iteratedDeriv 1 (W s) x).re = _
    rw [hTail s]
  have hRaw (s : Icc (a : ℝ) (T : ℝ)) (hs : (s : ℝ) ≤ t) (x : ℝ) :
      ‖h2Representative0 (U s) x‖ ≤ M := by
    have h := hAmp s ⟨s.property.1, hs⟩ x
    rw [hPhysical s,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    have hz : (↑(h2Representative0 (U s) x).re : ℂ) = h2Representative0 (U s) x := by
      apply Complex.ext <;> simp [hIm s x]
    rw [← hz, Complex.norm_real,Real.norm_eq_abs]
    linarith
  have hAE := H a T ha haT (h1D1 φ₀) u hu t (sub_pos.mp hLag) hLag₁ M hM₀.le hRaw
  have hb : ∀ x, ‖h2Representative1 (U t) x‖ ≤ 3*C*M^(4/3 : ℝ) := by
    have hp : ∀ᵐ x ∂volume, ‖h2Representative1 (U t) x‖ ≤ 3*C*M^(4/3 : ℝ) := by
      filter_upwards [hAE,h2Representative1_ae (U t)] with x heq hx
      rw [hx]
      have hStep := natural_staggered_derivative_step M C 1 1
        ‖(h2D1 (U t)) x‖ M (M^2) hM hC 0
      have hL : M ≤ 1*M^(1+((0 : ℕ) : ℝ)/3) := by simp
      have hN : M^2 ≤ 1*M^(2+((0 : ℕ) : ℝ)/3) := by norm_num
      have hE := hStep hL hN (by rw [← hAge]; convert heq using 1; ring)
      convert hE using 1; ring_nf
    have hc : Continuous (fun x => ‖h2Representative1 (U t) x‖) :=
      (h2Representative1 (U t)).continuous.norm
    have hEq : (fun x => max ‖h2Representative1 (U t) x‖ (3*C*M^(4/3 : ℝ))) =
        (fun _ : ℝ => 3*C*M^(4/3 : ℝ)) :=
      (Continuous.ae_eq_iff_eq (μ := volume) (hc.max continuous_const) continuous_const).mp
        (hp.mono fun _ hx => max_eq_right hx)
    intro x
    exact (le_max_left _ _).trans_eq (congrFun hEq x)
  intro x
  rw [hPhysical t, (hasDerivAt_twiceRe (hasDerivAt_h2Representative0 (U t) x)).deriv]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have he := (Complex.abs_re_le_norm (h2Representative1 (U t) x)).trans (hb x)
  linarith


end KS.Stability
