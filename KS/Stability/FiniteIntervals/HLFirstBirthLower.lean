import KS.Stability.FiniteIntervals.HLPhysicalAllAgeLower
import KS.Stability.FiniteIntervals.HLParentFirstSlice
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- The receiving patch's missing long-age lower estimate is paid on its
own fixed old birth interval; the terminal target includes both endpoints. -/
theorem finite_HL_first_birth_lower :
    ∃ C : ℝ, 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch s c u v r L : ℝ), 0<r → r^2≤1 → 1≤L → 0<s-4*r^4 →
      let T := r^4*L
      let W := r*L
      let H := physicalKSGalileanHeight φ hφ p epoch
      u≤c-11*W → c+11*W≤v →
      (∀ t∈Icc (s-4*r^4) (s+2*T),∀ z∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤(r^3)⁻¹) →
      ∀ x∈Icc (c-6*W) (c+6*W),r^2*(finiteProtectedHLValue (H s) u v (2*T) x-H (s+2*T) x)≤
        C*(Real.sqrt (2*L*Real.log (2+2*L))+2*(r^2)^2*L) := by
  obtain ⟨C,c1,rule⟩ := finite_HL_physical_all_age_lower
  refine ⟨C,c1,?_⟩
  intro φ hφ p epoch s c u v r L hr hr₁ hL past T W H left right old x hx
  have lp := zero_lt_one.trans_le hL
  have wp : 0<W := mul_pos hr lp
  have age : r^4*(2*L)=2*T := by dsimp [T]; ring
  have dist : 2*r*(2*L)=4*W := by dsimp [W]; ring
  have gap : x∈Ioo (u+2*r*(2*L)) (v-2*r*(2*L)) := by
    rw [dist]; exact ⟨by linarith only [left,hx.1,wp],by linarith only [right,hx.2,wp]⟩
  have R := rule φ hφ p epoch s u v x r (2*L) hr hr₁ (by positivity) past gap (by rwa [age])
  rw [age,show (r^2)^2*(2*L)=2*(r^2)^2*L by ring] at R
  exact R
end KS.Stability