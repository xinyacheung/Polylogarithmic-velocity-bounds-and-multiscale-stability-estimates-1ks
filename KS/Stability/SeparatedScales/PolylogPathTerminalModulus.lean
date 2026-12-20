import KS.Stability.SeparatedScales.PolylogPathCalibration
import KS.Stability.SeparatedScales.PolylogPathLinearModulus
open Set Finset Filter
namespace KS.Stability
/-- Fixed physical step and finite horizon. The growth in the
Lipschitz constant is only logarithmic in the number of steps. The
very last residual costs two pointwise residuals in the height increment. -/
theorem polylog_path_terminal_modulus (H R : ℕ→ℝ→ℝ) (N : ℕ) (h M D B : ℝ)
    (hp : 0<h) (mp : 0≤M) (dp : 0≤D)
    (smooth : ∀ i<N+1,Continuous (H i)) (lip : ∀ i<N+1,∀ x y,|H i x-H i y|≤M*|x-y|)
    (start : ∀ x,∃ v,HasDerivAt (H 0) v x ∧ |v|≤B)
    (eq : ∀ i<N+1,∀ y,H (i+1) y=sInf (range (fun x => H i x+(y-x)^2/(2*h)))+R i y)
    (cap : ∀ i<N+1,∀ y,|R i y|≤D) :
    let E := 4*D/h
    let K := B+2*((Nat.log 2 (N+1)+1:ℕ):ℝ)*Real.sqrt (2*E)
    let F := fun y => H (N+1) y-R N y
    (∀ x y,|F y-F x|≤K*|y-x|) ∧ (∀ x y,|H (N+1) y-H (N+1) x|≤K*|y-x|+2*D) := by
  intro E K F
  obtain ⟨bell,cal⟩ := polylog_path_calibration H R (N+1) h M hp mp smooth lip eq
  have pos : 0<N+1 := Nat.succ_pos _
  have Kbound (x y : ℝ) : F y-F x≤K*|y-x|+(y-x)^2/(2*h) := by
    obtain ⟨P,last,onPath⟩ := cal x
    let v := fun i : ℕ => (P (i+1)-P i)/h
    have var := polylog_path_replacement H R P (N+1) h D hp cap bell onPath
    have endp := polylog_path_dyadic_endpoints v (N+1) pos E (by dsimp only [E]; positivity) var
    obtain ⟨u,first,price⟩ := start (P 0)
    have v₀ : v 0=u := polylog_first_foot_velocity (H 0) h (P 0) (P 1) u hp first (fun z => by
      have A := bell 0 pos z (P 1)
      have B := onPath 0 pos
      linarith only [A,B])
    have endN : |v N|≤K := by
      have Habs := abs_sub_le (v N) (v 0) 0
      simp only [sub_zero,v₀] at Habs
      simp only [Nat.add_sub_cancel,v₀] at endp
      dsimp only [K]; linarith only [endp,Habs,price]
    have low := onPath N (Nat.lt_succ_self N)
    rw [last] at low
    have up := bell N (Nat.lt_succ_self N) (P N) y
    have expansion : (y-P N)^2/(2*h)-(x-P N)^2/(2*h)=v N*(y-x)+(y-x)^2/(2*h) := by
      dsimp only [v]; rw [last]; field_simp; ring
    have cost : v N*(y-x)≤K*|y-x| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right endN (abs_nonneg _))
    dsimp only [F]; linarith only [low,up,expansion,cost]
  have Fbound := polylog_path_linear_modulus F K h hp Kbound
  refine ⟨Fbound,?_⟩
  intro x y
  have residual := abs_sub (R N y) (R N x)
  have pay : |R N y-R N x|≤2*D := by linarith only [residual,cap N (Nat.lt_succ_self N) y,cap N (Nat.lt_succ_self N) x]
  rw [show H (N+1) y-H (N+1) x=(F y-F x)+(R N y-R N x) by dsimp only [F]; ring]
  exact (abs_add_le ..).trans (add_le_add (Fbound x y) pay)
end KS.Stability