import KS.Stability.Reverse.JointLocalParentHeight
import KS.Stability.Reverse.JointLocalActionPathAE
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability
theorem separated_scale_receiver_height_time (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch : ℝ) {a b s T r : ℝ} (rp : 0<r) (r1 : r^2≤1)
    (early : 0<s-4*r^4)
    (cap : ∀ t∈Icc (s-4*r^4) (s+T),∀ z∈Icc (a-8*r) (b+8*r),
      |physicalKSGalileanVelocity φ hφ p epoch t z|≤(r^3)⁻¹) :
    let _M := (r^3)⁻¹
    let H := fun t => physicalKSGalileanHeight φ hφ p epoch (s+t)
    ∃ B : ℝ≥0,∀ x∈Icc a b,LipschitzOnWith B (fun t=>H t x) (Icc 0 T) := by
  intro M H
  have sp : 0<s := by linarith only [early,pow_nonneg rp.le 4]
  obtain ⟨J,J1,jet⟩ := physicalKS_galilean_rectangle_jets_of_protected_amplitude
  have field (t : ℝ) (ht : t∈Icc s (s+T)) (x : ℝ) (hx : x∈Icc a b) :
      |physicalKSGalileanVelocity φ hφ p epoch t x|≤M ∧
      |deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-epoch))|≤J/r^4 ∧
      |iteratedDeriv 3 (physicalKSHeightSlope φ hφ t) (x+p*(t-epoch))|≤J/r^6 := by
    have q := jet φ hφ p epoch rp r1 early cap t ht x hx
    refine ⟨cap t ⟨by linarith only [ht.1,pow_nonneg rp.le 4],ht.2⟩ x
      ⟨by linarith only [hx.1,rp],by linarith only [hx.2,rp]⟩,?_,q 3 (by decide)⟩
    simpa only [iteratedDeriv_one] using q 1 (by decide)
  obtain ⟨space,time⟩ := physicalKS_galilean_height_rectangle_bounds φ hφ p epoch sp field
  have span (t : ℝ) (ht : t∈Icc 0 T) : s+t∈Icc s (s+T) := by constructor <;> linarith only [ht.1,ht.2]
  let K := J/r^4+J/r^6+M^2/2
  have kp : 0≤K := by dsimp only [K]; positivity
  have mp : 0≤M := by dsimp only [M]; positivity
  refine ⟨⟨K,kp⟩,?_⟩
  intro x hx
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht u hu
  have cl:=time _ (span t ht) _ (span u hu) x hx
  rw [add_sub_add_left_eq_sub] at cl
  exact cl

end KS.Stability
