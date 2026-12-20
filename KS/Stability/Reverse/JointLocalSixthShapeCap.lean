import KS.Stability.Reverse.JointLocalSixExistingBox
import KS.Stability.Reverse.JointNormalizedShapeJetIdentity
open Set MeasureTheory
namespace KS.Stability

/-- Sixth derivative of the actual wave-fitting residual on the protected
Galilean rectangle, at the same physical time. The only amplitude used
is the one from this rectangle. -/
theorem reverse_joint_local_sixth_shape_cap :
    ∃ B ≥ 1, ∀ {φ : H1} {hφ} {p s a b u v r t k ξ m θ J Z : ℝ},
    0<r → r^2≤1 → 0<a-4*r^4 →
    (∀ τ∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
      |physicalKSGalileanVelocity φ hφ p s τ z|≤(r^3)⁻¹) →
    t∈Icc a b → 0<k → 0<θ → θ≤1 → 0≤J → 0≤Z → θ≤J*k^3*r^3 →
    ∀ (Φ : ℝ→ℝ),ContDiff ℝ 6 Φ → (∀ y, |iteratedDeriv 6 Φ y|≤Z) →
    let U := physicalKSHeightSlope φ hφ t
    let f := fun y => (U (ξ+k⁻¹*y)-m)/k^3-Φ y
    ContDiff ℝ 6 f ∧ ∀ y, ξ+k⁻¹*y-p*(t-s)∈Icc u v →
      |iteratedDeriv 6 f y|≤(B*J^3+Z)/θ^3 := by
  obtain ⟨B,hB,H⟩ := reverse_joint_six_galilean_existing_box
  refine ⟨B,hB,?_⟩
  intro φ hφ p s a b u v r t k ξ m θ J Z rp r1 age amp ht kp tp t1 jp zp win Φ cf cap U f
  have t0 : 0<t := (age.trans_le (sub_le_self a (by positivity))).trans_le ht.1
  obtain ⟨smooth,E⟩ := reverse_joint_normalized_shape_jet_identity (φ:=φ) (hφ:=hφ) (k:=k)
    (ξ:=ξ) (m:=m) t0 kp 6 (by decide) Φ cf
  refine ⟨smooth,?_⟩
  intro y hy
  let z := ξ+k⁻¹*y
  have hi := H φ hφ p s rp r1 age amp t ht _ hy 6 (by decide)
  rw [sub_add_cancel] at hi
  change |iteratedDeriv 6 U z|≤B/r^9 at hi
  have hi' := (le_div_iff₀ (pow_pos rp 9)).mp hi
  have vc := pow_le_pow_left₀ tp.le win 3
  have raw : |iteratedDeriv 6 U z/(k^3*k^6)|≤B*J^3/θ^3 := by
    rw [abs_div,abs_of_pos (show 0<k^3*k^6 by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left vc (abs_nonneg (iteratedDeriv 6 U z)),
      mul_le_mul_of_nonneg_right hi' (show 0≤J^3*k^9 by positivity)]
  have θ3 : θ^3≤1 := by simpa using pow_le_pow_left₀ tp.le t1 3
  have zv : Z≤Z/θ^3 := (le_div_iff₀ (pow_pos tp 3)).mpr (by nlinarith only [mul_nonneg zp (sub_nonneg.mpr θ3)])
  rw [E]
  exact ((abs_sub _ _).trans (add_le_add raw ((cap y).trans zv))).trans_eq (by ring)
end KS.Stability
