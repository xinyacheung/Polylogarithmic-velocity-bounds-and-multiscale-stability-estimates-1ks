import KS.Stability.Clamped.BackwardSection
open Set MeasureTheory
open scoped NNReal BigOperators
namespace KS.Stability
variable {T : ℝ≥0} {n : ℕ}
theorem section_transpose_pair (a : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) :
    (∑ i,(∑ j,a i j*u j)*v i)=∑ j,u j*∑ i,a i j*v i := by
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _; ring

theorem clamped_finite_pairing (a : Fin n → Fin n → C(TimeInterval T,ℝ))
    (X Y : ℝ → Fin n → ℝ)
    (hX : ∀ t : TimeInterval T,∀ i,HasDerivAt (fun r => X r i) (∑ j,a i j t*X t.val j) t.val)
    (hY : ∀ t : TimeInterval T,∀ i,HasDerivAt (fun r => Y r i) (-(∑ j,a j i t*Y t.val j)) t.val) :
    ∀ t : TimeInterval T,(∑ i,X t.val i*Y t.val i)=(∑ i,X 0 i*Y 0 i) := by
  let E := fun r : ℝ => ∑ i,X r i*Y r i
  have H (t : TimeInterval T) : HasDerivAt E 0 t.val := by
    have H := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hX t i).mul (hY t i))
    have Z := section_transpose_pair (fun i j => a i j t) (X t.val) (Y t.val)
    simp only [Pi.mul_apply,mul_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib,Z,add_neg_cancel] at H
    exact H
  intro t
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t.val)
    (f := E) (f' := fun _ => (0:ℝ)) (fun r hr => H ⟨r,by
      rw [uIcc_of_le t.property.1] at hr; exact ⟨hr.1,hr.2.trans t.property.2⟩⟩)
    (intervalIntegrable_const)
  exact sub_eq_zero.mp (by simpa only [intervalIntegral.integral_zero] using q.symm)
end KS.Stability