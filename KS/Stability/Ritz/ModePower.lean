import KS.Stability.Ritz.TrueModes
open Finset
namespace KS.Stability.RitzMode
noncomputable def powerLayer (l : ℕ→List RitzMode) : ℕ→ℕ→List RitzMode
  | 0,n => if n=0 then [⟨1,0⟩] else []
  | p+1,n => (List.range (n+1)).flatMap fun k=>times (l k) (powerLayer l p (n-k))
theorem mass_flat {ι : Type*} (is : List ι) (rows : ι→List RitzMode) :
    mass (is.flatMap rows)=(is.map (fun k=>mass (rows k))).sum := by
  induction is with
  | nil => simp [mass]
  | cons h t ih =>
    change mass (rows h++t.flatMap rows)=mass (rows h)+_
    rw [show ∀ l r,mass (l++r)=mass l+mass r by intros;simp [mass],ih]
    rw [List.sum_eq_foldr]
theorem map_range_sum {A : Type*} [AddCommMonoid A] (f : ℕ→A) (N : ℕ) : ((List.range N).map f).sum=∑ k∈range N,f k := by
  induction N with
  | zero => simp
  | succ N ih => simp [List.range_succ,sum_range_succ,ih]
theorem mass_power (l : ℕ→List RitzMode) (p n : ℕ) :
    4^n*mass (powerLayer l p n)=ritzWeightedPower (fun k=>4^k*mass (l k)) p n := by
  induction p generalizing n with
  | zero => by_cases hn : n=0 <;> simp [powerLayer,hn,mass,ritzWeightedPower]
  | succ p ih =>
    simp only [powerLayer,mass_flat,map_range_sum,ritzWeightedPower]
    rw [mul_sum]
    apply sum_congr rfl;intro k hk
    have kn : k≤n := by simpa using mem_range.mp hk
    rw [mass_times,←ih,show (4:ℝ)^n=4^k*4^(n-k) by rw [←pow_add,Nat.add_sub_of_le kn]]
    ring
end KS.Stability.RitzMode
