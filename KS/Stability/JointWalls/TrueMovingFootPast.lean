import KS.Stability.Estimates.ProtectedActualFootError
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The measured physical velocity on a single moving enlarged tube
supplies the exact parabolic past required by the true localized jet estimate,
also at either end of the observation interval. -/
theorem joint_wall_true_moving_foot_past (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (a b p epoch G D V : ℝ) (hV : 1≤V) :
    let r := V^(-1/3:ℝ)
    let center := fun s=>G+p*(s-epoch)
    0<a-4*r^4 →
    (∀ s∈Icc (a-4*r^4) b,∀ z,|z-center s|≤D+8*r → |physicalKSHeightSlope φ hφ s z-p|≤V) →
    ∀ t∈Icc a b,∀ x,|x-center t|≤D → ProtectedActualFootPast φ hφ p t x V := by
  intro r center early cap t ht x hx
  have rp : 0≤r := Real.rpow_nonneg (zero_le_one.trans hV) _
  refine ⟨hV,by change 0<t-4*r^4;linarith only [early,ht.1],?_⟩
  intro α hα β hβ
  have time : t+r^4*α∈Icc (a-4*r^4) b := by
    constructor
    · nlinarith only [ht.1,mul_le_mul_of_nonneg_left hα.1 (show 0≤r^4 by positivity)]
    · nlinarith only [ht.2,mul_nonpos_of_nonneg_of_nonpos (show 0≤r^4 by positivity) hα.2]
  apply cap _ time _
  have coord : x+r*β+p*(r^4*α)-center (t+r^4*α)=(x-center t)+r*β := by dsimp only [center];ring
  rw [coord]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg rp]
  have size := mul_le_mul_of_nonneg_left (abs_le.mpr hβ) rp
  linarith only [size,hx]
end KS.Stability