import KS.Stability.Localization.PhysicalPotentialTimeFaces
import KS.Stability.Localization.FixedKernelSlice
open Set MeasureTheory SchwartzMap Filter
namespace KS.Stability
theorem local_height_average_time (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b : ℝ) (lp : 0<L) (ab : a≤b) (pos : ∀ t∈Icc a b,0<epoch+r^4*(L*t))
    (k : ℕ → ℝ → ℝ) (ck : ∀ i≤3,Continuous (k i))
    (dk : ∀ i<3,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (k i) (k (i+1) y) y)
    (wall : ∀ i<3,k i (-1)=0 ∧ k i 1=0) (D M : ℝ) (hd : 0≤D)
    (bd : ∀ i≤3,∀ y∈Icc (-1:ℝ) 1,|k i y|≤D)
    (nv : |(L^3)⁻¹|≤1) (et : |r^2/L|≤1) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let H := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    (∀ t∈Icc a b,(∫ y in (-1:ℝ)..1,(U t y)^2)≤M) →
    |∫ y in (-1:ℝ)..1,k 0 y*H b y-k 0 y*H a y|≤(b-a)*(3*D*(2+M)) := by
  intro U H mass
  rw [local_physical_potential_time_faces φ hφ p epoch x₀ r L a b lp ab pos k ck dk wall]
  let g := fun t => ∫ y in (-1:ℝ)..1,-k 0 y*(U t y)^2/2+((L^3)⁻¹*k 3 y+(r^2/L)*k 1 y)*U t y
  have P (t : ℝ) (ht : t∈Icc a b) : |g t|≤3*D*(2+M) := by
    have hc := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (pos t ht)
    have h := local_fixed_kernel_slice (U t) (k 0) (k 1) (k 3) _ _ D M nv et hd
      ((hc.continuous.pow 2).intervalIntegrable _ _)
      (fun y hy => ⟨bd 0 (by decide) y hy,bd 1 (by decide) y hy,bd 3 (by decide) y hy⟩) (mass t ht)
    rw [←abs_neg,←intervalIntegral.integral_neg] at h
    convert h using 3
    funext y; ring
  have Q := intervalIntegral.norm_integral_le_of_norm_le_const (f:=g) (a:=a) (b:=b) (C:=3*D*(2+M))
    (fun t ht => by simpa only [Real.norm_eq_abs] using P t ((uIoc_of_le ab ▸ ht : t∈Ioc a b) |> fun h => ⟨h.1.le,h.2⟩))
  change |∫ t in a..b,g t|≤(b-a)*(3*D*(2+M))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab),mul_comm] using Q
end KS.Stability
