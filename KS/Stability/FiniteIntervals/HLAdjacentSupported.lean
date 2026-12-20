import KS.Stability.FiniteIntervals.HLSupportSlope
open Set
namespace KS.Stability
/-- A lower supporting parabola is sampled only at the two true outer
points. The two chains may use different physical birth times at each scale. -/
theorem finite_HL_adjacent_supported (F : ℝ → ℝ) (x r h p D : ℝ)
    (hr : 0<r) (hh : 0<h) (hD : 0≤D) (n : ℕ) (E : ℕ → ℝ) (hE : ∀ i<n,0≤E i) :
    let q := fun i : ℕ => (2:ℝ)^i*r
    let R := q n
    2*r≤R →
    (∀ i<n,(F (x+2*q i)-F (x+q i))/q i-(F (x+q i)-F x)/q i≤E i) →
    (∀ i<n,(F (x+r)-F (x+r-q i))/q i-(F (x+r-q i)-F (x+r-2*q i))/q i≤E i) →
    p*R-D-R^2/(2*h)≤F (x+R)-F x →
    p*(r-R)-D-(r-R)^2/(2*h)≤F (x+r-R)-F x →
    |(F (x+r)-F x)/r-p|≤2*(D/R+R/(2*h)+(∑ i∈Finset.range n,E i)/2) := by
  intro q R large left right bounds leftbounds
  have Epos : 0≤(∑ i∈Finset.range n,E i)/2 := div_nonneg (Finset.sum_nonneg
    (fun i hi => hE i (Finset.mem_range.mp hi))) (by norm_num)
  obtain ⟨hl,hu⟩ := finite_HL_adjacent_doubling F x r hr n E left right
  exact finite_HL_support_slope F x r R h p D _ hr large hh hD Epos bounds leftbounds hl hu
end KS.Stability
