import KS.Stability.FiniteIntervals.HLFirstUnitRectangle
import KS.Stability.FiniteIntervals.ProtectedHLSlowHeight
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Moving from the old Galilean reference epoch to the receiving
normalization is an exact shift of the physical center. -/
theorem finite_HL_first_unit_actual_frame (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch target X rs t y : ℝ) :
    physicalKSNormalizedVelocity φ hφ p target (X+p*(target-epoch)) rs t y=
      rs^3*physicalKSGalileanVelocity φ hφ p epoch (target+rs^4*t) (X+rs*y) := by
  dsimp only [physicalKSNormalizedVelocity,physicalKSGalileanVelocity]
  rw [show X+p*(target-epoch)+rs*y+p*(target+rs^4*t-target)=X+rs*y+p*(target+rs^4*t-epoch) by ring]
/-- All input slices at their genuine old birth centers supply P1 of
the actual natural KS orbit, ready for the logarithmic parent theorem. -/
theorem finite_HL_first_unit_actual_rectangle (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p q epoch target X r k L D S K : ℝ) (hr : 0<r) (hk : 0<k) (price : K≤k^5) :
    let rs := r/k
    let B := k*L/2
    let W := r*L
    let T := r^4*L
    let Z := fun t => target+rs^4*t
    let Y := fun z => X+rs*z
    let V := physicalKSGalileanVelocity φ hφ (p+q) epoch
    let U := physicalKSNormalizedVelocity φ hφ (p+q) target (X+(p+q)*(target-epoch)) rs
    (∀ t∈Icc (-D) 0,∀ z∈Icc (-S) S,
      let s := Z t-2*T
      let x₀ := Y z+q*(s-epoch)
      let c := x₀-q*(s-epoch)
      r^5*(∫ x in c-W/2..c+W/2,(V (s+2*T) x)^2)≤K) →
    ∀ t∈Icc (-D) 0,∀ z∈Icc (-S) S,(∫ y in z-B..z+B,(U t y)^2)≤1 := by
  intro rs B W T Z Y V U slices t ht z hz
  have P := finite_HL_first_unit_rectangle V q epoch target X r k L D S K hr hk price slices t ht z hz
  exact (by simpa only [U,finite_HL_first_unit_actual_frame] using P)
end KS.Stability