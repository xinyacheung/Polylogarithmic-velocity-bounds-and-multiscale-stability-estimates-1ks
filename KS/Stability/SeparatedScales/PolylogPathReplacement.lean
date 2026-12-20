import KS.Stability.SeparatedScales.PolylogPathVariance
import Mathlib.Algebra.BigOperators.Intervals
open Finset
namespace KS.Stability
theorem polylog_path_telescope (f : ℕ→ℝ) {a b : ℕ} (le : a≤b) :
    (∑ i∈Finset.Ico a b,(f (i+1)-f i))=f b-f a := by
  have P (n : ℕ) : (∑ i∈Finset.range n,(f (i+1)-f i))=f n-f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  rw [Finset.sum_Ico_eq_sub _ le,P,P]; ring

/-- Almost-Hopf--Lax dynamics with a bounded *endpoint* residual.
A calibrated path minimizes each of its subsegments against the
straight competitor, so its physical velocities obey the variance bound. -/
theorem polylog_path_replacement (H R : ℕ→ℝ→ℝ) (P : ℕ→ℝ) (N : ℕ) (h D : ℝ)
    (hp : 0<h) (cap : ∀ i<N,∀ y,|R i y|≤D)
    (bell : ∀ i<N,∀ x y,H (i+1) y≤H i x+(y-x)^2/(2*h)+R i y)
    (cal : ∀ i<N,H (i+1) (P (i+1))=H i (P i)+(P (i+1)-P i)^2/(2*h)+R i (P (i+1))) :
    let v := fun i => (P (i+1)-P i)/h
    ∀ a b : ℕ,a<b → b≤N →
      let S := Finset.Ico a b
      let m := (∑ i∈S,v i)/(S.card:ℝ)
      (∑ i∈S,(v i-m)^2)≤(S.card:ℝ)*(4*D/h) := by
  intro v a b ab bn S m
  have sp : 0<S.card := by simp only [S,Nat.card_Ico]; omega
  let L := fun i : ℕ => P a+((i:ℝ)-(a:ℝ))*h*m
  have sumv : h*(∑ i∈S,v i)=P b-P a := by
    rw [Finset.mul_sum]
    convert polylog_path_telescope P ab.le using 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [v]; field_simp
  have size : (S.card:ℝ)=(b:ℝ)-(a:ℝ) := by simp only [S,Nat.card_Ico,Nat.cast_sub ab.le]
  have avg : (S.card:ℝ)*m=∑ i∈S,v i := by
    have ne : (S.card:ℝ)≠0 := by exact_mod_cast sp.ne'
    dsimp only [m]; field_simp
  have ends : L a=P a ∧ L b=P b := by
    constructor
    · simp [L]
    · dsimp only [L]; rw [←size]; nlinarith only [sumv,congrArg (fun u : ℝ => h*u) avg]
  have step (i : ℕ) : L (i+1)-L i=h*m := by dsimp only [L]; push_cast; ring
  have V (i : ℕ) : (P (i+1)-P i)^2/(2*h)=h/2*(v i)^2 := by dsimp only [v]; field_simp
  let r := fun i => R i (P (i+1))
  let e := fun i => R i (L (i+1))
  apply polylog_path_variance S v r e h D hp sp (fun i hi => (abs_le.mp (cap i ((Finset.mem_Ico.mp hi).2.trans_le bn) _)).1)
    (fun i hi => (abs_le.mp (cap i ((Finset.mem_Ico.mp hi).2.trans_le bn) _)).2)
  have eg : (∑ i∈S,(h/2*(v i)^2+r i))=H b (P b)-H a (P a) := by
    rw [←polylog_path_telescope (fun i => H i (P i)) ab.le]
    apply Finset.sum_congr rfl
    intro i hi
    have E := cal i ((Finset.mem_Ico.mp hi).2.trans_le bn)
    rw [V] at E
    dsimp only [r]; linarith
  have other : H b (L b)-H a (L a)≤∑ i∈S,(h/2*m^2+e i) := by
    rw [←polylog_path_telescope (fun i => H i (L i)) ab.le]
    apply Finset.sum_le_sum
    intro i hi
    have E := bell i ((Finset.mem_Ico.mp hi).2.trans_le bn) (L i) (L (i+1))
    rw [step,show (h*m)^2/(2*h)=h/2*m^2 by field_simp] at E
    dsimp only [e]; linarith
  rwa [eg,←ends.1,←ends.2]
end KS.Stability