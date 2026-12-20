import KS.Stability.Estimates.BlockSchur
import Mathlib.Analysis.InnerProductSpace.Basic
open scoped BigOperators
namespace KS.Stability
/-- Uniform finite Bessel bound for shifted interval tests with summable
absolute Gram rows. The choice of each interval may depend on its scale. -/
theorem local_dyadic_gram_bessel {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Finset ι) (f : H) (g : ι → H) (C : ℝ) (hC : 0≤C)
    (row : ∀ i∈s, ∑ j∈s, |inner ℝ (g i) (g j)|≤C) :
    ∑ i∈s, (inner ℝ (g i) f)^2≤C*‖f‖^2 := by
  classical
  let a := fun i => inner ℝ (g i) f
  let Y := ∑ i∈s,a i • g i
  let S := ∑ i∈s,(a i)^2
  have P : inner ℝ Y f=S := by
    simp only [Y,S,a,sum_inner,real_inner_smul_left,pow_two]
  let k := fun i j => |inner ℝ (g i) (g j)|
  have sym i j : k i j=k j i := congrArg abs (real_inner_comm ..)
  have gram : ‖Y‖^2=∑ i∈s,∑ j∈s,(a i*a j)*inner ℝ (g i) (g j) := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [Y,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (g j) (g i)]
  have bd i j : (a i*a j)*inner ℝ (g i) (g j)≤((a i)^2*k i j+(a j)^2*k j i)/2 := by
    rw [←sym i j]
    have Kp : 0≤k i j := abs_nonneg _
    calc _ ≤ |(a i*a j)*inner ℝ (g i) (g j)| := le_abs_self _
         _ = |a i| *|a j| *k i j := by rw [abs_mul,abs_mul]
         _ ≤ _ := by
           have T : |a i| * |a j| ≤ ((a i)^2+(a j)^2)/2 := by
             nlinarith only [sq_nonneg (abs (a i)-abs (a j)),sq_abs (a i),sq_abs (a j)]
           linarith only [mul_le_mul_of_nonneg_right T Kp]
  have r : (∑ i∈s,∑ j∈s,(a i)^2*k i j)≤C*S := by
    calc _ = ∑ i∈s,(a i)^2*(∑ j∈s,k i j) := by simp only [Finset.mul_sum]
         _ ≤ ∑ i∈s,(a i)^2*C := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (row i hi) (sq_nonneg _)
         _ = _ := by rw [←Finset.sum_mul,mul_comm]
  have yy : ‖Y‖^2≤C*S := by
    rw [gram]
    apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => bd i j))).trans
    simp only [←Finset.sum_div,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f:=fun i j => (a j)^2*k j i)]
    linarith only [r]
  have cs := real_inner_le_norm Y f
  rw [P] at cs
  have sp : 0≤S := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases z : S=0
  · change S≤_; rw [z]; positivity
  · have sq := pow_le_pow_left₀ sp cs 2
    have H := mul_le_mul_of_nonneg_right yy (sq_nonneg ‖f‖)
    change S≤_
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne sp (Ne.symm z))
    nlinarith only [sq,H]
end KS.Stability




