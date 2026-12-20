import KS.Stability.Ritz.FastCauchyBoxes
namespace KS.Stability.ShotIntBox
theorem sum_hit (N : ℕ) (k : ℕ) (v : ℕ→ShotIntBox) :
    (finSum N fun t=>if t.val=k then v t.val else whole 0)=(if k<N then v k else whole 0) := by
  induction N generalizing k v with
  | zero => simp [finSum]
  | succ N ih =>
    cases k with
    | zero =>
      rw [finSum];simp only [Fin.val_zero,ite_true,Fin.val_succ,Nat.succ_ne_zero,ite_false,Nat.zero_lt_succ]
      have empty (m : ℕ) : (finSum m fun _=>whole 0)=whole 0 := by
        induction m with
        | zero => rfl
        | succ m hm => rw [finSum,hm];rfl
      rw [empty];cases v 0 with | mk a b => cases a;cases b;simp [add,whole,ShotIntBall.add,ShotIntBall.whole]
    | succ k =>
      rw [finSum];simp only [Fin.val_zero,Nat.zero_ne_add_one,ite_false,Fin.val_succ,Nat.succ.injEq,Nat.succ_lt_succ_iff]
      have H:=ih k (fun i=>v (i+1))
      rw [H]
      split <;> simp [add,whole,ShotIntBall.add,ShotIntBall.whole]
theorem fastColumn_eq (A B : Table) (n k : ℕ) : fastColumn A B n k=cauchyColumn A B n k := by
  unfold fastColumn cauchyColumn
  congr 1;funext i
  unfold fastBinProduct binProduct
  congr 1;funext s
  by_cases sk : s.val≤k
  · have eq (t : Fin (n-i.val+1)) : s.val+t.val=k ↔ t.val=k-s.val := by omega
    simp only [eq]
    rw [sum_hit (n-i.val+1) (k-s.val) (fun u=>(A i.val s.val).mul (B (n-i.val) u))]
    by_cases ok : k-s.val≤n-i.val
    · simp [sk,ok,show k-s.val<n-i.val+1 by omega]
    · simp [sk,ok,show ¬k-s.val<n-i.val+1 by omega]
  · have eq (t : Fin (n-i.val+1)) : ¬s.val+t.val=k := by omega
    simp only [eq,ite_false,sk,false_and]
    have H:=sum_hit (n-i.val+1) (n-i.val+1) (fun _=>whole 0)
    simpa using H.symm

end KS.Stability.ShotIntBox
