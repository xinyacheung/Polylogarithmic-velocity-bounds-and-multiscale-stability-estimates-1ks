import KS.Stability.Reverse.JointNormalizedFrozenSlots
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Passing from the raw wave-scaled jets to the actual sampled normalizer
costs the relative center and amplitude errors, at the same matched point. -/
theorem reverse_joint_normalized_jet_distance (raw ref : Fin 5 → ℝ)
    (b h α ε ε₀ B δ η : ℝ) (bp : 1≤B) (dp : 0≤δ) (ep : 0≤η) (e₁ : η≤1/2)
    (rj : ∀ i,|raw i-ref i|≤δ) (rB : ∀ i,|ref i|≤B)
    (s : |h|≤η) (ratio : |α-1|≤η) (eb : |ε₀|≤B) (hb : b=(raw 0-h)/α) :
    let X : Fin 7 → ℝ := ![b,raw 1/α,raw 2/α,raw 3/α,raw 4/α,α,ε]
    let Y : Fin 7 → ℝ := ![ref 0,ref 1,ref 2,ref 3,ref 4,1,ε₀]
    let d := 2*(δ+(B+1)*η)+|ε-ε₀|
    dist X Y≤d ∧ Y∈Metric.closedBall 0 B ∧ X∈Metric.closedBall 0 (B+d) := by
  intro X Y d
  have Bp := zero_le_one.trans bp
  have a₀ : (1:ℝ)/2≤α := by linarith only [(abs_le.mp ratio).1,e₁]
  have ap : 0<α := by linarith only [a₀]
  have Rp : 0≤d := by dsimp only [d]; positivity
  have frac (i : Fin 5) (g : ℝ) (bound : |g|≤η) : |(raw i-g)/α-ref i|≤d := by
    have eq : (raw i-g)/α-ref i=((raw i-ref i)-g-(α-1)*ref i)/α := by field_simp; ring
    rw [eq,abs_div,abs_of_pos ap]
    apply (div_le_iff₀ ap).2
    have Q := abs_sub (raw i-ref i-g) ((α-1)*ref i)
    have E := abs_sub (raw i-ref i) g
    rw [abs_mul] at Q
    have Z := mul_le_mul ratio (rB i) (abs_nonneg _) ep
    dsimp only [d] at *
    nlinarith only [Q,E,Z,rj i,bound,mul_le_mul_of_nonneg_left a₀ Rp,abs_nonneg (ε-ε₀)]
  have fr (i : Fin 5) : |raw i/α-ref i|≤d := by simpa only [sub_zero] using frac i 0 (by simpa only [abs_zero] using ep)
  have f₀ : |b-ref 0|≤d := hb ▸ frac 0 h s
  have hη : η≤d := by dsimp only [d]; nlinarith only [dp,ep,mul_nonneg Bp ep,abs_nonneg (ε-ε₀)]
  have eδ : |ε-ε₀|≤d := by dsimp only [d]; linarith only [show 0≤2*(δ+(B+1)*η) by positivity]
  have D : dist X Y≤d := by
    apply (dist_pi_le_iff Rp).2; intro i; rw [Real.dist_eq]
    fin_cases i <;> first | exact f₀ | exact fr 1 | exact fr 2 | exact fr 3 | exact fr 4 | exact ratio.trans hη | exact eδ
  have one : |(1:ℝ)|≤B := by simpa only [abs_one] using bp
  have Yb : Y∈Metric.closedBall 0 B := by
    apply (dist_pi_le_iff Bp).2; intro i; rw [Real.dist_eq]; simp only [Pi.zero_apply,sub_zero]
    fin_cases i <;> first | exact rB 0 | exact rB 1 | exact rB 2 | exact rB 3 | exact rB 4 | exact one | exact eb
  refine ⟨D,Yb,?_⟩
  exact (dist_triangle X Y 0).trans (by linarith only [D,show dist Y 0≤B from Yb])
end KS.Stability
