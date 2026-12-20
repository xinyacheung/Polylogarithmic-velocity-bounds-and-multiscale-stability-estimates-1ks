import KS.Stability.PhysicalSpace.WindowS1
import KS.Stability.Estimates.OneGainUniform

open Set
open scoped BigOperators
namespace KS.Stability

/-- Concatenation of physical window gains, with fixed energy equivalence
and a linear total background clock. The resulting constants are chosen
before the list of windows or the horizon is supplied. -/
theorem linear_total_clock (w v A : ℝ) (hw : 0 < w) (hv : 0 ≤ v) (hA : 0 ≤ A) :
    ∃ C β : ℝ, 0 < C ∧ 0 ≤ β ∧ ∀ (E B b : ℕ → ℝ) (n : ℕ) (t : ℝ),
    (∀ i, 0 ≤ E i) → (∀ i, 0 ≤ B i) → (∀ i, 0 ≤ b i) →
    (∑ i ∈ Finset.range n, (B i+b i)) ≤ A*(1+t) →
    (let q := Real.exp (-1/2)
     let D := 2*Real.exp (1/2)*((1-q)⁻¹+(1-q)⁻¹*q)
     let p := Real.exp (-1/4)
     ∀ i < n, let g := B i+b i
              let N := Real.sqrt (((v+D*g)/w)*Real.exp ((1+3/w)*g))
              let c := (max N (Real.sqrt 2)/p)*((1-p)⁻¹+(1-p)⁻¹*p)
              E (i+1)-E i ≤ (v*B i+b i)*(c*c/w)*E i) →
    E n ≤ C*Real.exp (β*t)*E 0 := by
  let q := Real.exp (-1/2)
  let D := 2*Real.exp (1/2)*((1-q)⁻¹+(1-q)⁻¹*q)
  let p := Real.exp (-1/4)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨K,hK,step⟩ := one_gain_uniform w v D (1+3/w) p ((1-p)⁻¹+(1-p)⁻¹*p)
    hw hv hD (by positivity)
  refine ⟨Real.exp (2*K*A),2*K*A,Real.exp_pos _,by positivity,?_⟩
  intro E B b n t hE hB hb htotal hlocal
  let F := fun i => E (min i n)
  have H := window_gain_product F (fun i => B i+b i) K hK (fun i => hE _)
    (fun i => add_nonneg (hB i) (hb i)) (by
      intro i
      by_cases h : i < n
      · simpa only [F,min_eq_left h.le,min_eq_left (Nat.succ_le_of_lt h)] using
          step (B i) (b i) (E i) (E (i+1)) (hB i) (hb i) (hE i) (hlocal i h)
      · have hh : n ≤ i := by omega
        simp only [F,min_eq_right hh,min_eq_right (show n ≤ i+1 by omega),sub_self]
        exact mul_nonneg (mul_nonneg (mul_nonneg hK (add_nonneg (hB i) (hb i))) (Real.exp_nonneg _)) (hE _)) n
  simp only [F,min_self,Nat.zero_min] at H
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ 2*K))) (hE 0)
  rw [show 2*K*(A*(1+t))=2*K*A+(2*K*A)*t by ring,Real.exp_add] at he
  exact H.trans (by simpa only [mul_comm (E 0)] using he)

end KS.Stability