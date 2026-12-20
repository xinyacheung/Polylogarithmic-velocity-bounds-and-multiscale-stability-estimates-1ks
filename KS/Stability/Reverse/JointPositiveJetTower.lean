import KS.Stability.Reverse.JointPositiveJetRestart
import KS.Stability.Reverse.JointPositiveJetProduct
open Set MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- All finite spatial derivatives of the same original mild solution admit
continuous H² representatives on every strictly positive strip. The top
representative restarts at every later point with the genuine Leibniz source. -/
theorem reverse_joint_positive_jet_tower (T : ℝ≥0) (f : L2)
    (u : Trajectory T) (hu : IsWeightedMildSolution 0 T f u)
    (n : ℕ) (d : ℝ≥0) (dp : 0<d) (dt : d≤T) :
    ∃ U : ℕ → C(Icc (d:ℝ) (T:ℝ),H2),
      U 0=mildH2TrajectoryFrom 0 d T dp f u ∧
      (∀ i<n,∀ t,h2ToL2 (U (i+1) t)=h2D1 (U i t)) ∧
      jetRestarts (U n) (squareJetCurve U n) := by
  induction n generalizing d with
  | zero =>
    let P := mildH2TrajectoryFrom 0 d T dp f u
    refine ⟨fun _ => P,rfl,by simp,?_⟩
    intro b db bt i t
    let V := mildH2TrajectoryFrom 0 b T (dp.trans_le db) f u
    have ov (s : Icc (b:ℝ) (T:ℝ)) : P (i s)=V s :=
      mildH2TrajectoryFrom_overlap 0 d b T dp (dp.trans_le db) f u hu _ _ rfl
    have eq : jetProject h2ToL2 ((squareJetCurve (fun _ => P) 0).comp i)=h2TailSquareData h2ToL2 V := by
      apply ContinuousMap.ext
      intro s
      change h2ToL2 (h2Mul (P (i s)) (P (i s)))=_
      rw [ov]
      rfl
    have H := congrArg (fun X : C(Icc (b:ℝ) (T:ℝ),H2) => X t)
      (h2TailRestart_eq_mildH2TrajectoryFrom 0 b T (dp.trans_le db) bt f u hu)
    change P (i t)=evolutionH2 0 _ (P (i (h2TailStartTime bt)))-_ 
    rw [eq,ov,ov]
    exact H.symm
  | succ n ih =>
    let a := d/2
    have ap : 0<a := half_pos dp
    have ad : a<d := half_lt_self dp
    obtain ⟨X,x0,graph,R⟩ := ih a ap (ad.le.trans dt)
    let i := includeH2TailInterval a d T ad.le
    let G := squareJetCurve X n
    obtain ⟨Z,zp⟩ := reverse_joint_delayed_jet_lift ad dt (X n) G R
    let Y : ℕ → C(Icc (d:ℝ) (T:ℝ),H2) := fun j => if j=n+1 then Z else (X j).comp i
    have old (j : ℕ) (h : j≤n) : Y j=(X j).comp i := ite_eq_right (by omega)
    have new : Y (n+1)=Z := ite_eq_left rfl
    have gr (j : ℕ) (h : j<n+1) (t : Icc (d:ℝ) (T:ℝ)) :
        h2ToL2 (Y (j+1) t)=h2D1 (Y j t) := by
      rw [old j (by omega)]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h'|rfl
      · rw [old (j+1) (by omega)]
        exact graph j h' (i t)
      · rw [new]
        exact zp t
    have matchG (s : Icc (d:ℝ) (T:ℝ)) : G (i s)=squareJetCurve Y n s := by
      apply reverse_joint_square_jet_congr (N:=n) <;> try omega
      intro j hj
      rw [old j hj]
      rfl
    refine ⟨Y,?_,gr,?_⟩
    · rw [old 0 (Nat.zero_le _),x0]
      apply ContinuousMap.ext
      intro s
      exact mildH2TrajectoryFrom_overlap 0 a d T ap dp f u hu _ _ rfl
    · rw [new]
      apply reverse_joint_inherit_jet_restart ad.le (X n) G _ _ R zp
      intro s
      rw [matchG]
      exact (reverse_joint_square_jet_deriv (fun j => Y j s) (n+1) (fun j hj => gr j hj s)
        n 0 0 (by omega)).symm
end KS.Stability
