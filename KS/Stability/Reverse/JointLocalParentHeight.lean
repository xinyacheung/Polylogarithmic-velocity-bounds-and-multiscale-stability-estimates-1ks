import KS.Stability.FiniteIntervals.HLPhysicalShortAge
open Set MeasureTheory SchwartzMap
namespace KS.Stability

/-- Continuity of the true height jointly in elapsed time and Galilean
position on a single closed protected rectangle, with the original
sharp spatial velocity cap. -/
theorem reverse_joint_local_parent_height (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch : ℝ) {a b s T r : ℝ} (rp : 0<r) (r1 : r^2≤1)
    (early : 0<s-4*r^4)
    (cap : ∀ t∈Icc (s-4*r^4) (s+T),∀ z∈Icc (a-8*r) (b+8*r),
      |physicalKSGalileanVelocity φ hφ p epoch t z|≤(r^3)⁻¹) :
    let M := (r^3)⁻¹
    let H := fun t => physicalKSGalileanHeight φ hφ p epoch (s+t)
    ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ Icc a b) ∧
      ∀ t∈Icc 0 T,∀ x∈Icc a b,∀ y∈Icc a b, |H t x-H t y|≤M*|x-y| := by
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
  constructor
  · apply (show LipschitzOnWith ⟨M+K,add_nonneg mp kp⟩ (Function.uncurry H) (Icc 0 T ×ˢ Icc a b) from ?_).continuousOn
    apply LipschitzOnWith.of_dist_le_mul
    rintro ⟨t,x⟩ ⟨ht,hx⟩ ⟨u,y⟩ ⟨hu,hy⟩
    have sp := space _ (span t ht) x hx y hy
    have cl := time _ (span t ht) _ (span u hu) y hy
    rw [add_sub_add_left_eq_sub] at cl
    change |H t x-H u y|≤(M+K)*max |t-u| |x-y|
    have tri := abs_sub_le (H t x) (H t y) (H u y)
    change |H t x-H t y|≤M*|x-y| at sp
    change |H t y-H u y|≤K*|t-u| at cl
    nlinarith only [sp,cl,tri,mul_le_mul_of_nonneg_left (le_max_left |t-u| |x-y|) kp,
      mul_le_mul_of_nonneg_left (le_max_right |t-u| |x-y|) mp]
  · exact fun t ht => space _ (span t ht)

end KS.Stability
