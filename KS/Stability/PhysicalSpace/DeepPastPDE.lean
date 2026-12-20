import KS.Stability.PhysicalSpace.DeepPastGeometry
import KS.Stability.PhysicalSpace.SlopePDE
import Mathlib.Analysis.Calculus.MeanValue

open Set

namespace KS.Stability

/-- Identify the true physical height flux with the lower two velocity
jets used to bound its material-time increment in a protected box. -/
theorem physicalKS_height_linear_term_velocity (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    physicalKSHeightLinearTerm φ hφ t x =
      -(deriv (physicalKSHeightSlope φ hφ t) x)-
        iteratedDeriv 3 (physicalKSHeightSlope φ hφ t) x := by
  have h₁ := congrFun (physicalKSHeightSlope_iteratedDeriv φ hφ ht 1 (by decide)) x
  have h₃ := congrFun (physicalKSHeightSlope_iteratedDeriv φ hφ ht 3 (by decide)) x
  rw [iteratedDeriv_one] at h₁
  rw [h₁,h₃]
  unfold physicalKSHeightLinearTerm
  simp only [Complex.add_re]
  ring

/-- Only the actual jets in the fixed comparison box are needed for the
time increment. The velocity cap in the squared transport term is
likewise imposed only in that box. -/
theorem physicalKS_height_time_increment_from_local_jets (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    {a b c d M L₁ L₃ : ℝ} (ha : 0 < a) (hab : a ≤ b) (_hM : 0 ≤ M)
    (hJ : ∀ t ∈ Icc a b, ∀ x ∈ Icc c d,
      |physicalKSHeightSlope φ hφ t x| ≤ M ∧
      |deriv (physicalKSHeightSlope φ hφ t) x| ≤ L₁ ∧
      |iteratedDeriv 3 (physicalKSHeightSlope φ hφ t) x| ≤ L₃) :
    ∀ t ∈ Icc a b, ∀ x ∈ Icc c d,
      |physicalKSHeight φ hφ t x-physicalKSHeight φ hφ b x| ≤
        (L₁+L₃+M^2/2)*(b-t) := by
  intro t ht x hx
  have H (s : ℝ) (hs : s ∈ Icc a b) :=
    (physicalKSHeight_derivative_laws φ hφ (ha.trans_le hs.1) x).2
  have hN (s : ℝ) (hs : s ∈ Icc a b) :
      ‖physicalKSHeightLinearTerm φ hφ s x-(physicalKSHeightSlope φ hφ s x)^2/2‖ ≤
        L₁+L₃+M^2/2 := by
    obtain ⟨hu,h₁,h₃⟩ := hJ s hs x hx
    have hu₂ := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hu₂
    rw [Real.norm_eq_abs,physicalKS_height_linear_term_velocity φ hφ (ha.trans_le hs.1)]
    calc
      _ ≤ |-(deriv (physicalKSHeightSlope φ hφ s) x)-iteratedDeriv 3 (physicalKSHeightSlope φ hφ s) x| +
            |(physicalKSHeightSlope φ hφ s x)^2/2| := abs_sub _ _
      _ ≤ L₁+L₃+M^2/2 := by
        have h := abs_sub (-(deriv (physicalKSHeightSlope φ hφ s) x))
          (iteratedDeriv 3 (physicalKSHeightSlope φ hφ s) x)
        rw [abs_neg] at h
        have hsq : 0 ≤ (physicalKSHeightSlope φ hφ s x)^2/2 := by positivity
        rw [abs_of_nonneg hsq]
        linarith only [h,h₁,h₃,hu₂]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (H s hs).hasDerivWithinAt) hN (convex_Icc a b)
      (show b ∈ Icc a b from ⟨hab,le_rfl⟩) ht
  simpa only [Real.norm_eq_abs,abs_sub_comm t b,abs_of_nonneg (sub_nonneg.mpr ht.2)] using h

/-- Exact loss from a frozen chord on the genuine past, with the time
constant supplied by the actual pointwise physical PDE. -/
theorem physicalKS_deep_past_geometry_from_local_jets (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    {h a t₀ x₀ M L₁ L₃ X R : ℝ} (hh : 0 < h) (ha : 0 < a) (hat : a ≤ t₀)
    (hM : 0 < M) (h₁ : 0 ≤ L₁) (h₃ : 0 ≤ L₃) (hX : 0 < X)
    (hAmp : ∀ t ∈ Icc a t₀, ∀ x, |physicalKSHeightSlope φ hφ t x| ≤ M)
    (hJets : ∀ t ∈ Icc a t₀, ∀ x ∈ Icc (x₀-4*h*M) (x₀+4*h*M),
      |deriv (physicalKSHeightSlope φ hφ t) x| ≤ L₁ ∧
        |iteratedDeriv 3 (physicalKSHeightSlope φ hφ t) x| ≤ L₃)
    (hGap : X ≤ physicalKSHeightGap φ hφ h t₀ x₀)
    (hBudget : 2*(L₁+L₃+M^2/2)*(t₀-a)+2*M*R ≤ X/2) :
    ∀ t ∈ Icc a t₀, ∀ x, |x-x₀| ≤ R →
      (X/2)^2/(8*h^2*M^2) ≤ physicalKSFootGeometry φ hφ h hat (t,x) := by
  have hLip (t : ℝ) (ht : t ∈ Icc a t₀) (x y : ℝ) :
      |physicalKSHeight φ hφ t x-physicalKSHeight φ hφ t y| ≤ M*|x-y| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z (_ : z ∈ (univ : Set ℝ)) =>
        ((physicalKSHeight_derivative_laws φ hφ (ha.trans_le ht.1) z).1).hasDerivWithinAt)
      (fun z _ => by simpa only [Real.norm_eq_abs] using hAmp t ht z)
      convex_univ (mem_univ y) (mem_univ x)
  exact physicalKS_deep_past_geometry φ hφ hh ha hat hM (by positivity) hX hLip
    (physicalKS_height_time_increment_from_local_jets φ hφ ha hat hM.le
      (fun t ht x hx => ⟨hAmp t ht x,hJets t ht x hx⟩)) hGap hBudget


end KS.Stability
