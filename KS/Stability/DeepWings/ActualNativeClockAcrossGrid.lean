import KS.Stability.JointWalls.StrictPairFromCurvatureTrajectory
import Mathlib.Algebra.BigOperators.Fin
open Set MeasureTheory
open scoped BigOperators
namespace KS.Stability

/-- A fixed physical exceptional set is charged once over the whole
receiver mesh. Reversing each cell's elapsed time does not create one
copy of the clock per fine cell. -/
theorem actual_deep_wing_one_physical_clock_across_grid {n : ℕ}
    (t : Fin (n+1) → ℝ) (ord : Monotone t) (T : Fin n → ℝ)
    (clock : ∀ i,t i.castSucc+T i=t i.succ)
    (bad : Set ℝ) (bm : MeasurableSet bad) (C : ℝ) :
    let f := bad.indicator (fun _ : ℝ => C)
    let up := fun i r => f (t i.castSucc+T i-r)
    (∀ i,IntervalIntegrable (up i) volume 0 (T i)) ∧
      (∑ i,2*∫ r in 0..T i,up i r)=
      2*C*((volume.restrict (Ioc (t 0) (t (Fin.last n)))).real bad) := by
  intro f up
  have int {a b : ℝ} (ab : a≤b) : IntervalIntegrable f volume a b := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr ?_
    change Integrable (bad.indicator (fun _ : ℝ => C)) (volume.restrict (Ioc a b))
    exact (integrable_const C).indicator bm
  have rise (i : Fin n) : t i.castSucc≤t i.succ := ord (Fin.castSucc_le_succ i)
  have changeBounds (i : Fin n) : t i.castSucc+T i-T i=t i.castSucc := by ring
  have changeBounds' (i : Fin n) : t i.succ-T i=t i.castSucc := by rw [←clock i,changeBounds]
  refine ⟨?_,?_⟩
  · intro i
    have H := (int (rise i)).comp_sub_left (t i.castSucc+T i)
    have a0 : t i.castSucc+T i-t i.succ=0 := by rw [clock i,sub_self]
    have b0 : t i.castSucc+T i-t i.castSucc=T i := by ring
    simpa only [up,a0,b0] using H.symm
  have flipped (i : Fin n) :
      (∫ r in 0..T i,up i r)=∫ r in t i.castSucc..t i.succ,f r := by
    have H := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=T i) f (t i.castSucc+T i)
    simpa only [up,changeBounds' i,sub_zero,clock i] using H
  let z := fun k : ℕ => t ⟨min k n,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have zval (k : ℕ) (hk : k≤n) : z k=t ⟨k,Nat.lt_succ_of_le hk⟩ := by
    dsimp only [z]
    exact congrArg t (Fin.ext (min_eq_left hk))
  have ends : z 0=t 0 ∧ z n=t (Fin.last n) := ⟨zval 0 (Nat.zero_le _),zval n le_rfl⟩
  have int' (k : ℕ) (hk : k<n) : IntervalIntegrable f volume (z k) (z (k+1)) := by
    rw [zval k hk.le,zval (k+1) (Nat.succ_le_of_lt hk)]
    apply int
    exact ord (by change k≤k+1; omega)
  have agg := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (f:=f) (a:=z) (n:=n) int'
  rw [ends.1,ends.2] at agg
  have turn :
      (∑ i : Fin n,∫ r in t i.castSucc..t i.succ,f r)=∫ r in t 0..t (Fin.last n),f r := by
    rw [←agg,Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have K := Finset.mem_range.mp hk
    rw [zval k K.le,zval (k+1) (Nat.succ_le_of_lt K)]
    simp only [dite_eq_left K]
    have left : (⟨k,K⟩ : Fin n).castSucc = ⟨k,Nat.lt_succ_of_le K.le⟩ := Fin.ext rfl
    have right : (⟨k,K⟩ : Fin n).succ = ⟨k+1,Nat.lt_succ_of_le (Nat.succ_le_of_lt K)⟩ := Fin.ext (by simp)
    rw [left,right]
  calc
    _ = 2*(∑ i : Fin n,∫ r in t i.castSucc..t i.succ,f r) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => congrArg (fun x : ℝ => 2*x) (flipped i))
    _ = _ := by
      rw [turn,intervalIntegral.integral_of_le (ord (Fin.zero_le _))]
      dsimp only [f]
      rw [integral_indicator bm,integral_const,smul_eq_mul,measureReal_def,
        Measure.restrict_apply_univ,mul_comm _ C]
      simp only [measureReal_def,mul_assoc]

end KS.Stability
