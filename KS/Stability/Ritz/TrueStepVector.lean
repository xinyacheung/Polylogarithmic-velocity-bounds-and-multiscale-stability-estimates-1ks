import KS.Stability.Ritz.IndicatorBasis
import KS.Stability.Ritz.CellComplement
open Set MeasureTheory Finset
namespace KS.Stability
/-- The actual L² cell averages determine coefficients sqrt(h)*mean in
the normalized indicator basis, including the right endpoint of each
cell. Outside the retained window the finite vector vanishes. -/
theorem shock_ritz_true_step_vector (g:ℝ→ℝ) (N:ℕ) {h:ℝ} (hp:0<h):
    let a:=fun i:ℕ=>(i:ℝ)*h
    let m:=fun i:ℕ=>(∫ x in a i..a (i+1),g x)/h
    let u:=fun i:ℕ=>Real.sqrt h*m i
    let P:=fun x=>∑ i∈range N,u i*shockRitzBasis (a i) h x
    (∀ i<N,∀ x∈Ioc (a i) (a i+h),P x=m i) ∧ (∀ x>a N,P x=0) ∧
    ∀ i<N,IntervalIntegrable g volume (a i) (a (i+1)) →
      (∫ x in a i..a (i+1),g x-P x)=0:=by
  intro a m u P
  have step (i:ℕ):a (i+1)=a i+h:=by dsimp only [a];push_cast;ring
  have up {i j:ℕ} (H:i<j):a i+h≤a j:=by
    rw [←step];apply mul_le_mul_of_nonneg_right _ hp.le;exact_mod_cast Nat.succ_le_of_lt H
  have row (i:ℕ) (hin:i<N) (x:ℝ) (hx:x∈Ioc (a i) (a i+h)) : P x=m i:=by
    dsimp only [P];rw [Finset.sum_eq_single i]
    · rw [shockRitzBasis,indicator_of_mem hx]
      dsimp only [u];field_simp [(Real.sqrt_pos.mpr hp).ne']
    · intro j hj ne
      have off:x∉Ioc (a j) (a j+h):=by
        intro z;rcases lt_or_gt_of_ne ne with ji|ij
        · exact not_lt.mpr z.2 ((up ji).trans_lt hx.1)
        · exact not_lt.mpr (hx.2.trans (up ij)) z.1
      rw [shockRitzBasis,indicator_of_notMem off,mul_zero]
    · simp [hin]
  refine ⟨row,?_,?_⟩
  · intro x hx;apply Finset.sum_eq_zero;intro i hi
    have le:=up (Finset.mem_range.mp hi)
    have off:x∉Ioc (a i) (a i+h):=fun z=>not_lt.mpr (z.2.trans le) hx
    rw [shockRitzBasis,indicator_of_notMem off,mul_zero]
  · intro i hin ig
    have adj:a i≤a (i+1):=by rw [step];linarith
    have eq : (∫ x in a i..a (i+1),g x-P x)=∫ x in a i..a (i+1),g x-m i:=by
      apply intervalIntegral.integral_congr_ae;filter_upwards with x hx
      rw [uIoc_of_le adj,step] at hx;rw [row i hin x hx]
    rw [eq,intervalIntegral.integral_sub ig intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul]
    dsimp only [m];rw [show a (i+1)-a i=h by rw [step];ring];field_simp [hp.ne']; ring
end KS.Stability
