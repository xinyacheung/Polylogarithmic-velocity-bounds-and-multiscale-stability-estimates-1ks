import KS.Stability.Ritz.TrueModes
open Complex Finset
namespace KS.Stability
noncomputable def ritzRate (z : ℂ) (n k : ℕ) := (k:ℂ)*z+((n-k:ℕ):ℂ)*star z
theorem ritz_rate_add (z : ℂ) {i j s t : ℕ} (a : s ≤ i) (b : t ≤ j) :
    ritzRate z (i+j) (s+t)=ritzRate z i s+ritzRate z j t := by
  unfold ritzRate;rw [show i+j-(s+t)=i-s+(j-t) by omega];push_cast;ring
noncomputable def ritzSeriesEntry (ε : ℝ) (z ζ : ℂ) : ℕ→ℕ→ℂ
  | 0,k => if k=0 then -1 else 0
  | n+1,k => if h : k<n+2 then (ritzTrueMode ε z ζ n ⟨k,h⟩).coeff else 0
noncomputable def ritzBinValue (z : ℂ) (a : ℕ→ℂ) (n j : ℕ) (x : ℝ) :=
  ∑ k : Fin (n+1),RitzMode.eval ⟨a k.val,ritzRate z n k.val⟩ x j
theorem ritz_series_bin_value (ε : ℝ) (z ζ : ℂ) (n j : ℕ) (x : ℝ) :
    ritzBinValue z (ritzSeriesEntry ε z ζ n) n j x=RitzMode.value (ritzTrueLayer ε z ζ n) x j := by
  cases n with
  | zero => simp [ritzBinValue,ritzTrueLayer,ritzSeriesEntry,RitzMode.value,ritzRate,RitzMode.eval]
  | succ n =>
    rw [ritz_true_layer_value];apply sum_congr rfl
    intro k _
    simp only [ritzSeriesEntry,dite_eq_left k.isLt,RitzMode.eval,ritzTrueMode,ritzRate,shockMode]

end KS.Stability
