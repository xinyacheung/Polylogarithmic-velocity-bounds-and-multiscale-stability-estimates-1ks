import KS.Stability.Ritz.ModePower
open Finset
namespace KS.Stability.RitzMode
theorem good_power (l : ℕ→List RitzMode) {rate : ℝ} (hl : ∀ n z,z∈l n→z.Good n rate)
    (p n : ℕ) : ∀ z∈powerLayer l p n,z.Good n rate := by
  induction p generalizing n with
  | zero =>
    by_cases hn : n=0
    · subst n;intro z hz;simp [powerLayer] at hz;subst z;simp [Good]
    · simp [powerLayer,hn]
  | succ p ih =>
    intro z hz
    obtain ⟨k,hk,hz⟩:=List.mem_flatMap.mp hz
    have kn : k≤n := by simpa using List.mem_range.mp hk
    simpa [Nat.add_sub_of_le kn] using good_times (hl k) (ih (n-k)) z hz
theorem bound_value (l : List RitzMode) {n : ℕ} {rate : ℝ} (hl : ∀ z∈l,z.Good n rate) (j : ℕ) (x : ℝ) :
    ‖value l x j‖≤mass l*((101/100:ℝ)*n)^j*Real.exp (-(n:ℝ)*rate*x) := by
  induction l with
  | nil => simp [value,mass]
  | cons h t ih =>
    change ‖h.eval x j+value t x j‖≤(‖h.coeff‖+mass t)*_*_
    rw [add_mul,add_mul]
    exact (norm_add_le ..).trans (add_le_add (eval_bound (hl h (by simp)) x j) (ih (fun z hz=>hl z (by simp [hz]))))
end KS.Stability.RitzMode
