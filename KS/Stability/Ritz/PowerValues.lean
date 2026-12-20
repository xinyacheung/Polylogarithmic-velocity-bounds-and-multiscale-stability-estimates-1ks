import KS.Stability.Ritz.ModePower
open Finset
namespace KS.Stability.RitzMode
theorem value_flat {ι : Type*} (is : List ι) (rows : ι→List RitzMode) (x : ℝ) (j : ℕ) :
    value (is.flatMap rows) x j=(is.map (fun k=>value (rows k) x j)).sum := by
  induction is with
  | nil => simp [value]
  | cons h t ih =>
    change value (rows h++t.flatMap rows) x j=value (rows h) x j+_
    rw [show ∀ l r,value (l++r) x j=value l x j+value r x j by intros;simp [value],ih]
    rw [List.sum_eq_foldr]
theorem value_power (l : ℕ→List RitzMode) (x : ℝ) (s : Summable (fun k=>‖value (l k) x 0‖)) (p : ℕ) :
    Summable (fun n=>‖value (powerLayer l p n) x 0‖) ∧
    ∑' n,value (powerLayer l p n) x 0=(∑' k,value (l k) x 0)^p := by
  induction p with
  | zero =>
    have eq (n : ℕ) : value (powerLayer l 0 n) x 0=if n=0 then 1 else 0 := by
      by_cases hn : n=0 <;> simp [hn,powerLayer,value,eval]
    simp only [eq]
    constructor
    · simpa only [apply_ite,norm_one,norm_zero] using (hasSum_ite_eq (0:ℕ) (1:ℝ)).summable
    · simp
  | succ p ih =>
    have eq (n : ℕ) : value (powerLayer l (p+1) n) x 0=∑ k∈range (n+1),value (l k) x 0*value (powerLayer l p (n-k)) x 0 := by
      simp only [powerLayer,value_flat,map_range_sum,value_times]
    have H:=hasSum_sum_range_mul_of_summable_norm s ih.1
    have H' : HasSum (fun n=>value (powerLayer l (p+1) n) x 0) ((∑' k,value (l k) x 0)*∑' k,value (powerLayer l p k) x 0) := by simpa only [eq] using H
    exact ⟨H'.summable.norm,H'.tsum_eq.trans (by rw [ih.2,pow_succ'])⟩

end KS.Stability.RitzMode
