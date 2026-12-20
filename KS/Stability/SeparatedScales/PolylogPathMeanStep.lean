import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset
namespace KS.Stability
/-- A minimizer's oscillation on one interval bounds the discrepancy
between its mean and the mean on any nested interval of at least half the size. -/
theorem polylog_path_mean_step (v : ℕ→ℝ) (s t : Finset ℕ) (sub : s⊆t)
    (pos : 0<s.card) (ratio : t.card≤2*s.card) (b E : ℝ) (ep : 0≤E)
    (osc : (∑ i∈t,(v i-b)^2)≤(t.card:ℝ)*E) :
    |(∑ i∈s,v i)/(s.card:ℝ)-b|≤Real.sqrt (2*E) := by
  let m := (s.card:ℝ)
  let a := (∑ i∈s,v i)/m-b
  have mp : 0<m := by dsimp only [m]; exact_mod_cast pos
  have id : (∑ i∈s,(v i-b))=m*a := by
    rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const,nsmul_eq_mul]
    dsimp only [a,m]; field_simp [mp.ne']
  have CS := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : ℕ => (1:ℝ)) (fun i => v i-b)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,id] at CS
  have Z := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg (v i-b))
  have N : (t.card:ℝ)≤2*m := by dsimp only [m]; exact_mod_cast ratio
  have price := mul_le_mul_of_nonneg_left (Z.trans (osc.trans (mul_le_mul_of_nonneg_right N ep))) mp.le
  change (m*a)^2≤m*(∑ i∈s,(v i-b)^2) at CS
  have h : m^2*a^2≤m^2*(2*E) := by nlinarith only [CS,price]
  have ha := (le_of_mul_le_mul_left h (sq_pos_of_pos mp))
  exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using ha)

end KS.Stability