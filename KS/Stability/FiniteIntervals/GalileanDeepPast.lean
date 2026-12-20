import KS.Stability.FiniteIntervals.FrozenChord
import KS.Stability.PhysicalSpace.GalileanFrame

open Set

namespace KS.Stability

theorem hasDerivAt_physicalKSGalileanHeight_space (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s t x : ℝ) (ht : 0 < t) :
    HasDerivAt (physicalKSGalileanHeight φ hφ p s t)
      (physicalKSGalileanVelocity φ hφ p s t x) x := by
  have H := (physicalKSHeight_derivative_laws φ hφ ht (x+p*(t-s))).1
  have hX : HasDerivAt (fun z : ℝ => z+p*(t-s)) 1 x :=
    (hasDerivAt_id x).add_const _
  have hx := H.comp x hX
  have hp := (hasDerivAt_id x).const_mul p
  have h := (hx.fun_sub hp).sub_const (p^2*(t-s)/2)
  change HasDerivAt (fun z => physicalKSHeight φ hφ t (z+p*(t-s))-p*z-p^2*(t-s)/2)
    (physicalKSHeightSlope φ hφ t (x+p*(t-s))-p) x
  simpa only [Function.comp_def,id,mul_one] using h

/-- A genuinely protected finite Galilean rectangle is sufficient for
freezing the height chord. All velocity and derivative caps in this
statement are measured only on that physical moving rectangle. -/
theorem physicalKS_finite_Galilean_deep_past_from_jets (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s : ℝ)
    {a b u v h x₀ M L₁ L₃ X R : ℝ} (ha : 0 < a) (hab : a ≤ b) (huv : u ≤ v)
    (hh : 0 < h) (hM : 0 < M) (h₁ : 0 ≤ L₁) (h₃ : 0 ≤ L₃) (hX : 0 < X)
    (h₀ : x₀ ∈ Icc (u+4*h*M) (v-4*h*M))
    (hJets : ∀ t ∈ Icc a b, ∀ x ∈ Icc u v,
      |physicalKSGalileanVelocity φ hφ p s t x| ≤ M ∧
      |deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-s))| ≤ L₁ ∧
      |iteratedDeriv 3 (physicalKSHeightSlope φ hφ t) (x+p*(t-s))| ≤ L₃)
    (hGap : X ≤ physicalKSGalileanHeight φ hφ p s b x₀ -
      twoFootEnvelopeIn (physicalKSGalileanHeight φ hφ p s b) h u v x₀)
    (hBudget : 2*(L₁+L₃+M^2/2)*(b-a)+2*M*R ≤ X/2) :
    ∀ t ∈ Icc a b, ∀ x ∈ Icc (u+4*h*M) (v-4*h*M), |x-x₀| ≤ R →
      let H := physicalKSGalileanHeight φ hφ p s t
      ∃ l r, l ∈ Icc u v ∧ r ∈ Icc u v ∧ l < x ∧ x < r ∧
        twoFootEnvelopeIn H h u v l = H l ∧ twoFootEnvelopeIn H h u v r = H r ∧
        (∀ y ∈ Ioo l r, twoFootEnvelopeIn H h u v y < H y) ∧
        (X/2)^2/(8*h^2*M^2) ≤ (x-l)*(r-x)/(2*h^2) := by
  let H := physicalKSGalileanHeight φ hφ p s
  let U := physicalKSGalileanVelocity φ hφ p s
  have hS (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc u v) (y : ℝ) (hy : y ∈ Icc u v) :
      |H t x-H t y| ≤ M*|x-y| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hasDerivAt_physicalKSGalileanHeight_space φ hφ p s t z
        (ha.trans_le ht.1)).hasDerivWithinAt)
      (fun z hz => by simpa only [Real.norm_eq_abs] using (hJets t ht z hz).1)
      (convex_Icc u v) hy hx
  let K := L₁+L₃+M^2/2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hT (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc u v) :
      |H t x-H b x| ≤ K*(b-t) := by
    have hHd (τ : ℝ) (hτ : τ ∈ Icc a b) := hasDerivAt_physicalKSGalileanHeight_time φ hφ p s
      (ha.trans_le hτ.1) x
    have hN (τ : ℝ) (hτ : τ ∈ Icc a b) :
        ‖physicalKSHeightLinearTerm φ hφ τ (x+p*(τ-s))-(U τ x)^2/2‖ ≤ K := by
      obtain ⟨hu,h₁',h₃'⟩ := hJets τ hτ x hx
      have hu₂ := pow_le_pow_left₀ (abs_nonneg _) hu 2
      rw [sq_abs] at hu₂
      rw [Real.norm_eq_abs,physicalKS_height_linear_term_velocity φ hφ (ha.trans_le hτ.1)]
      have h := abs_sub (-(deriv (physicalKSHeightSlope φ hφ τ) (x+p*(τ-s))))
        (iteratedDeriv 3 (physicalKSHeightSlope φ hφ τ) (x+p*(τ-s)))
      rw [abs_neg] at h
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (by positivity : 0 ≤ (U τ x)^2/2)]
      dsimp [K,U] at *
      linarith only [h,h₁',h₃',hu₂]
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ => (hHd τ hτ).hasDerivWithinAt) hN (convex_Icc a b)
      (show b ∈ Icc a b from ⟨hab,le_rfl⟩) ht
    simpa only [Real.norm_eq_abs,abs_sub_comm t b,abs_of_nonneg (sub_nonneg.mpr ht.2)] using h
  intro t ht x hx hR
  dsimp only
  apply finiteTwoFoot_deep_geometry huv hh hM (half_pos hX) (hS t ht) hx
  have h := finiteTwoFoot_deep_gap_of_frozen_chord huv hab hh hM hX hS hT h₀ hGap t ht x hx
  have htB := mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 b) (by positivity : 0 ≤ 2*K)
  have hR' := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 2*M)
  change 2*K*(b-a)+2*M*R ≤ X/2 at hBudget
  linarith only [h,htB,hR',hBudget]


end KS.Stability
