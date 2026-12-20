import KS.Stability.SeparatedScales.PolylogPathMeanStep
import Mathlib.Data.Nat.Log
open Finset
namespace KS.Stability
/-- Uniform interval variances along a single minimizing path constrain
its last velocity by the first with just log-many nested averages. -/
theorem polylog_path_dyadic_endpoints (v : ℕ→ℝ) (N : ℕ) (np : 0<N) (E : ℝ) (ep : 0≤E)
    (osc : ∀ a b : ℕ,a<b → b≤N →
      let S := Finset.Ico a b
      let m := (∑ i∈S,v i)/(S.card:ℝ)
      (∑ i∈S,(v i-m)^2)≤(S.card:ℝ)*E) :
    |v (N-1)-v 0|≤2*((Nat.log 2 N+1:ℕ):ℝ)*Real.sqrt (2*E) := by
  let m := fun j : ℕ => min N (2^j)
  have mp (j : ℕ) : 0<m j := lt_min np (by positivity)
  have grow (j : ℕ) : m j≤m (j+1) := min_le_min_left _ (by rw [pow_succ]; omega)
  have double (j : ℕ) : m (j+1)≤2*m j := by
    dsimp only [m]; rw [pow_succ]
    rcases le_total N (2^j) with h|h
    · rw [min_eq_left h]; exact (min_le_left ..).trans (by omega)
    · rw [min_eq_right h]; exact (min_le_right ..).trans_eq (Nat.mul_comm ..)
  let A := fun j => Finset.Ico 0 (m j)
  let B := fun j => Finset.Ico (N-m j) N
  let mean := fun S : Finset ℕ => (∑ i∈S,v i)/(S.card:ℝ)
  have ac (j : ℕ) : (A j).card=m j := by simp [A]
  have bc (j : ℕ) : (B j).card=m j := by simp only [B,Nat.card_Ico]; exact Nat.sub_sub_self (min_le_left N (2^j))
  have within (j : ℕ) : m j≤N := min_le_left .. 
  have stepA (j : ℕ) : |mean (A j)-mean (A (j+1))|≤Real.sqrt (2*E) :=
    polylog_path_mean_step v _ _ (Finset.Ico_subset_Ico le_rfl (grow j)) (by rw [ac]; exact mp j)
      (by rw [ac,ac]; exact double j) _ _ ep (osc 0 (m (j+1)) (mp _) (within _))
  have stepB (j : ℕ) : |mean (B j)-mean (B (j+1))|≤Real.sqrt (2*E) :=
    polylog_path_mean_step v _ _ (Finset.Ico_subset_Ico (Nat.sub_le_sub_left (grow j) N) le_rfl) (by rw [bc]; exact mp j)
      (by rw [bc,bc]; exact double j) _ _ ep (osc (N-m (j+1)) N (by have := mp (j+1); omega) le_rfl)
  have acc (f : ℕ→ℝ) (step : ∀ j,|f j-f (j+1)|≤Real.sqrt (2*E)) (j : ℕ) :
      |f 0-f j|≤(j:ℝ)*Real.sqrt (2*E) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have H := (abs_sub_le (f 0) (f j) (f (j+1))).trans (add_le_add ih (step j))
      simpa only [Nat.cast_succ,add_mul,one_mul] using H
  let J := Nat.log 2 N+1
  have endm : m J=N := min_eq_left (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le
  have start : m 0=1 := by simp [m,Nat.one_le_iff_ne_zero.mpr np.ne']
  have zeroA : mean (A 0)=v 0 := by simp [mean,A,start]
  have zeroB : mean (B 0)=v (N-1) := by
    have H : N-1+1=N := by omega
    have eq : B 0={N-1} := by dsimp only [B]; rw [start]; nth_rw 2 [←H]; exact Nat.Ico_succ_singleton _
    simp [mean,eq]
  have same : B J=A J := by simp [B,A,endm]
  have one := acc (fun j => mean (B j)) stepB J
  have two := acc (fun j => mean (A j)) stepA J
  simp only [zeroA,zeroB,same] at one two
  have H := abs_sub_le (v (N-1)) (mean (A J)) (v 0)
  rw [abs_sub_comm (mean (A J)) (v 0)] at H
  change _≤2*(J:ℝ)*Real.sqrt (2*E)
  linarith only [H,one,two]

end KS.Stability
