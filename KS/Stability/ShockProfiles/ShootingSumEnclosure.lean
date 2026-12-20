import KS.Stability.ShockProfiles.ShootingBoxJets
import KS.Stability.ShockProfiles.ShootingDerivativePrice
open Complex Finset
namespace KS.Stability
/-- Transfer a certified finite real part and a complex tail norm to
the real part of the complete series. -/
theorem shot_sum_near (F : ℕ→ℂ) (N : ℕ) {c d e : ℝ}
    (finite : |(∑ k : Fin N,F k.val).re-c|≤d)
    (tail : Summable (fun i => F (i+N)))
    (price : ‖∑' i,F (i+N)‖≤e) : |(∑' i,F i).re-c|≤d+e := by
  have H := ((summable_nat_add_iff N).mp tail).sum_add_tsum_nat_add N
  rw [←Fin.sum_univ_eq_sum_range] at H
  rw [←H,Complex.add_re,show (∑ k : Fin N,F k.val).re+(∑' i,F (i+N)).re-c=
    ((∑ k : Fin N,F k.val).re-c)+(∑' i,F (i+N)).re by ring]
  exact (abs_add_le ..).trans (add_le_add finite ((Complex.abs_re_le_norm _).trans price))
theorem shot_rad_near (B : ShockBall) (c d : ℚ) (x : ℝ)
    (h : B.Holds x) (q : abs (B.mid-c)+B.rad≤d) : |x-(c:ℝ)|≤(d:ℝ) := by
  have Q : |(B.mid:ℝ)-(c:ℝ)|+(B.rad:ℝ)≤(d:ℝ) := by exact_mod_cast q
  have H := abs_add_le (x-(B.mid:ℝ)) ((B.mid:ℝ)-(c:ℝ))
  rw [sub_add_sub_cancel] at H
  change |x-(B.mid:ℝ)|≤(B.rad:ℝ) at h
  linarith
theorem shot_uniform_jet_tail (j : ℕ) (hj : j=0 ∨ j=2) :
    (1+1/(16:ℝ))^j/5<1 ∧ (1+1/(16:ℝ))^(j+1)/5<1 ∧
    ((1.01:ℝ)*16)^j*(1/5:ℝ)^15/(1-(1+1/(16:ℝ))^j/5)≤2/10^8 ∧
    2*((1.01:ℝ)*16)^(j+1)*(1/5:ℝ)^15/(1-(1+1/(16:ℝ))^(j+1)/5)≤1/10^6 := by
  rcases hj with rfl|rfl <;> norm_num
end KS.Stability