import KS.Stability.Ritz.BinnedProduct
import KS.Stability.Ritz.PowerValues
open Finset
namespace KS.Stability
noncomputable def ritzBinPower (a : ℕ→ℕ→ℂ) : ℕ→ℕ→ℕ→ℂ
  | 0,n,k => if n=0 ∧ k=0 then 1 else 0
  | p+1,n,k => ∑ i∈range (n+1),ritzBins i (n-i) (a i) (ritzBinPower a p (n-i)) k
theorem ritz_bin_power_value (ε : ℝ) (z ζ : ℂ) (p n j : ℕ) (x : ℝ) :
    let a:=ritzSeriesEntry ε z ζ
    let l:=ritzTrueLayer ε z ζ
    ritzBinValue z (ritzBinPower a p n) n j x=RitzMode.value (RitzMode.powerLayer l p n) x j := by
  intro a l
  have B (p n : ℕ) (y : ℝ) : ritzBinValue z (ritzBinPower a p n) n 0 y=RitzMode.value (RitzMode.powerLayer l p n) y 0 := by
    induction p generalizing n with
    | zero => by_cases hn : n=0 <;> simp [ritzBinPower,ritzBinValue,RitzMode.powerLayer,hn,RitzMode.value,RitzMode.eval,ritzRate]
    | succ p ih =>
      have add (i : ℕ) (hi : i∈range (n+1)) :
          ritzBinValue z (ritzBins i (n-i) (a i) (ritzBinPower a p (n-i))) n 0 y=
          RitzMode.value (l i) y 0*RitzMode.value (RitzMode.powerLayer l p (n-i)) y 0 := by
        have h : i+(n-i)=n := Nat.add_sub_of_le (by simpa using mem_range.mp hi)
        simpa only [h,ih,a,l,ritz_series_bin_value] using ritz_bin_product z i (n-i) (a i) (ritzBinPower a p (n-i)) y
      simp only [RitzMode.powerLayer,RitzMode.value_flat,RitzMode.map_range_sum,RitzMode.value_times]
      rw [←sum_congr rfl add]
      simp only [ritzBinValue,ritzBinPower,RitzMode.eval,sum_mul];rw [sum_comm]
  induction j generalizing x with
  | zero => exact B p n x
  | succ j ih =>
    have E : (fun y=>ritzBinValue z (ritzBinPower a p n) n j y)=(fun y=>RitzMode.value (RitzMode.powerLayer l p n) y j) := funext ih
    have D:=ritz_bin_jets z (ritzBinPower a p n) n j x
    rw [E] at D
    exact D.unique (RitzMode.value_deriv _ j x)
end KS.Stability
