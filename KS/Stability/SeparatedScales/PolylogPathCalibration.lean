import KS.Stability.SeparatedScales.PolylogPathMinimum
import KS.Stability.SeparatedScales.PolylogPathDyadicEndpoints
import KS.Stability.SeparatedScales.PolylogPathReplacement
open Set Finset Filter
namespace KS.Stability
/-- A calibrated discrete path through a prescribed terminal point
exists for every finite number of actual Hopf--Lax steps. -/
theorem polylog_path_calibration (H R : ℕ→ℝ→ℝ) (N : ℕ) (h M : ℝ) (hp : 0<h) (mp : 0≤M)
    (smooth : ∀ i<N,Continuous (H i)) (lip : ∀ i<N,∀ x y,|H i x-H i y|≤M*|x-y|)
    (eq : ∀ i<N,∀ y,H (i+1) y=sInf (range (fun x => H i x+(y-x)^2/(2*h)))+R i y) :
    (∀ i<N,∀ x y,H (i+1) y≤H i x+(y-x)^2/(2*h)+R i y) ∧
    ∀ y,∃ P : ℕ→ℝ,P N=y ∧ ∀ i<N,H (i+1) (P (i+1))=H i (P i)+(P (i+1)-P i)^2/(2*h)+R i (P (i+1)) := by
  have step (i : ℕ) (hi : i<N) (y : ℝ) := polylog_path_minimum (H i) M h y mp hp (smooth i hi) (fun x => lip i hi x y)
  constructor
  · intro i hi x y
    obtain ⟨z,best,sz⟩ := step i hi y
    rw [eq i hi y,sz]; exact add_le_add (best x) le_rfl
  · have path (n : ℕ) (hn : n≤N) : ∀ y,∃ P : ℕ→ℝ,P n=y ∧ ∀ i<n,H (i+1) (P (i+1))=H i (P i)+(P (i+1)-P i)^2/(2*h)+R i (P (i+1)) := by
      induction n with
      | zero => intro y; exact ⟨fun _ => y,rfl,by intro i hi; omega⟩
      | succ n ih =>
        intro y
        have nN : n<N := by omega
        obtain ⟨x,_,sx⟩ := step n nN y
        obtain ⟨P,last,cal⟩ := ih (by omega) x
        let Q := fun i : ℕ => if i=n+1 then y else P i
        have endQ : Q (n+1)=y := by simp [Q]
        refine ⟨Q,endQ,?_⟩
        intro i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with low|same
        · simpa only [Q,ite_eq_right (by omega : i+1≠n+1),ite_eq_right (by omega : i≠n+1)] using cal i low
        · subst i
          rw [endQ,show Q n=x by simpa [Q] using last,eq n nN y,sx]
    exact path N le_rfl

end KS.Stability
