import KS.Stability.PhysicalSpace.LinearizedHeightWeakPDE
import KS.Stability.PhysicalSpace.HeightLaw

open MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction

namespace KS.Stability

/-- On each positive slice, the physical velocity in the height weight is twice
the actual half-height coefficient of the linearized mild equation. -/
theorem physicalKSHeightSlope_eq_twice_shifted_ae (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (t : TimeInterval T) (ht : 0 < s + timeNNReal t) :
    ∀ᵐ x : ℝ, physicalKSHeightSlope φ₀ hφ ((s + timeNNReal t : ℝ≥0) : ℝ) x =
      2 * (shiftedKSHeightSlope φ₀ hφ s T t x).re := by
  let r := s + timeNNReal t
  let b := r / 2
  let B := r + 1
  have hb : 0 < b := half_pos ht
  have hbr : b ≤ r := (half_lt_self ht).le
  have hrB : r ≤ B := le_add_of_nonneg_right zero_le_one
  have hbB : b ≤ B := hbr.trans hrB
  let a : Set.Icc (b : ℝ) (B : ℝ) := ⟨r, by exact_mod_cast hbr, by exact_mod_cast hrB⟩
  let Φ := globalHeightRestriction B (globalHeight φ₀ hφ)
  let u := heightSlopeTrajectory B Φ
  let U := mildH2TrajectoryFrom 0 b B hb (h1D1 φ₀) u
  have hWP := globalHeight_schwartzIntegral φ₀ hφ B
  have hcoeff : h2ToL2 (U a) = shiftedKSHeightSlope φ₀ hφ s T t := by
    rw [show h2ToL2 (U a) = u (includeTimeIntervalFrom b B a) from
      h2ToL2_mildH2TrajectoryFrom 0 b B hb (h1D1 φ₀) u
        (heightSlope_mild_of_schwartzIntegral B φ₀ Φ hWP) a]
    rfl
  have hs : (fun y => globalHeightRepresentativeTime φ₀ hφ (r : ℝ) y) =
      (h1Representative (Φ (includeTimeIntervalFrom b B a)) : ℝ → ℂ) :=
    congrArg (fun f : ℝ →ᵇ ℂ => (f : ℝ → ℂ))
      (globalHeightRepresentativeTime_restriction_apply φ₀ hφ B (includeTimeIntervalFrom b B a))
  have hd := (heightRepresentative_spatialDerivatives_on_tail b B hb hbB φ₀ Φ hWP a).2
  filter_upwards [h2Representative0_ae (U a)] with x hx
  change 2 * (iteratedDeriv 1 (fun y => globalHeightRepresentativeTime φ₀ hφ (r : ℝ) y) x).re = _
  rw [hs, (hd x).1, hx, hcoeff]


/-- The two polarized products are precisely the physical drift times the
spatial derivative of the primitive, as an almost-everywhere identity. -/
theorem linearizedHeight_physical_source_ae (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (t : TimeInterval T) (ht : 0 < s + timeNNReal t) (z : L2) :
    let u := shiftedKSHeightSlope φ₀ hφ s T t
    (productL1 u z + productL1 z u) =ᵐ[volume]
      (fun x => (physicalKSHeightSlope φ₀ hφ ((s + timeNNReal t : ℝ≥0) : ℝ) x : ℂ) * z x) := by
  let u := shiftedKSHeightSlope φ₀ hφ s T t
  change (productL1 u z + productL1 z u) =ᵐ[volume] _
  have hu : ∀ᵐ x : ℝ, (u x).im = 0 :=
    (star_eq_self_iff_ae_im_eq_zero u).mp (real_shiftedKSHeightSlope φ₀ hφ s T t)
  filter_upwards [Lp.coeFn_add (productL1 u z) (productL1 z u), coeFn_productL1 u z,
    coeFn_productL1 z u, hu, physicalKSHeightSlope_eq_twice_shifted_ae φ₀ hφ s T t ht]
    with x hsum h₁ h₂ hi hp
  have hc : ((physicalKSHeightSlope φ₀ hφ ((s + timeNNReal t : ℝ≥0) : ℝ) x : ℝ) : ℂ) =
      u x + u x := by
    apply Complex.ext
    · simpa only [NNReal.coe_add, Complex.ofReal_re, Complex.add_re, two_mul, u] using hp
    · simp [hi]
  rw [hsum, Pi.add_apply, h₁, h₂, hc]
  ring

end KS.Stability


