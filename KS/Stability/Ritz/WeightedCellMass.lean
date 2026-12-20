import KS.Stability.Ritz.ProjectorMesh
open MeasureTheory Set
namespace KS.Stability
/-- Each true step multiplier is a certified lower bound for the
physical quartic weight on its own cell. Both orthogonal blocks keep the
same lower multiplier, including the independent cell moments of g. -/
theorem shock_ritz_weighted_cell_mass (g w :ℝ→ℝ) (N:ℕ) (l:ℕ→ℝ) {h:ℝ} (hp:0<h)
    (wcont:Continuous w) (i1:IntervalIntegrable g volume 0 (N*h))
    (i2:IntervalIntegrable (fun x=>(g x)^2) volume 0 (N*h))
    (lower:∀ i<N,∀ x∈Icc ((i:ℝ)*h) (((i:ℝ)+1)*h),l i≤w x) :
    let a:=fun i:ℕ=>(i:ℝ)*h
    let m:=fun i:ℕ=>(∫ x in a i..a (i+1),g x)/h
    let p:=fun i:ℕ=>h*(m i)^2
    let H:=fun i:ℕ=>∫ x in a i..a (i+1),(g x-m i)^2
    (∑ i∈Finset.range N,(p i+H i))=(∫ x in (0:ℝ)..(N*h),(g x)^2) ∧
    (∑ i∈Finset.range N,l i*(p i+H i))≤∫ x in (0:ℝ)..(N*h),w x*(g x)^2:=by
  intro a m p H
  have step (i:ℕ) : a (i+1)-a i=h:=by simp [a];ring
  have inc (i:ℕ) : a i<a (i+1):=by linarith only [step i,hp]
  have sub (i:ℕ) (hi:i≤N) : a i≤a N:=mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hp.le
  have z (i:ℕ) : 0≤a i:=by dsimp only [a];positivity
  have box {u v:ℝ} (u0:0≤u) (uv:u≤v) (vn:v≤a N) : uIcc u v⊆uIcc 0 (a N):=by
    rw [uIcc_of_le uv,uIcc_of_le (z _)];exact Icc_subset_Icc u0 vn
  have iw : IntervalIntegrable (fun x=>w x*(g x)^2) volume 0 (a N):=i2.continuousOn_mul wcont.continuousOn
  suffices all : ∀ i≤N,(∑ j∈Finset.range i,(p j+H j))=(∫ x in (0:ℝ)..a i,(g x)^2) ∧
      (∑ j∈Finset.range i,l j*(p j+H j))≤∫ x in (0:ℝ)..a i,w x*(g x)^2 from all N le_rfl
  intro i hi
  induction i with
  | zero=>simp [a]
  | succ i ih=>
    have hN:=Nat.lt_of_succ_le hi
    have hh:=box (z i) (inc i).le (sub _ hi)
    have h0:=box le_rfl (z i) (sub i hN.le)
    have cell:=(shock_ritz_cell_complement g (inc i) (i1.mono_set hh) (i2.mono_set hh)).2.1
    rw [step i] at cell
    change p i+H i=_ at cell
    have pay : l i*(p i+H i)≤∫ x in a i..a (i+1),w x*(g x)^2:=by
      rw [cell,←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (inc i).le ((i2.mono_set hh).const_mul _) (iw.mono_set hh)
      intro x hx;apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply lower i hN;simpa only [a,Nat.cast_add,Nat.cast_one] using hx
    have ih0:=ih hN.le
    rw [Finset.sum_range_succ,Finset.sum_range_succ,
      ←intervalIntegral.integral_add_adjacent_intervals (i2.mono_set h0) (i2.mono_set hh),
      ←intervalIntegral.integral_add_adjacent_intervals (iw.mono_set h0) (iw.mono_set hh)]
    exact ⟨congrArg₂ (·+·) ih0.1 cell,add_le_add ih0.2 pay⟩
end KS.Stability