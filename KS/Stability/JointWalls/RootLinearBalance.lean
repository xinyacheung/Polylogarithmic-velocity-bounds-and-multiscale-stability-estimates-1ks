import KS.Stability.JointWalls.RootLinearTest
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Linear Duhamel pairing with a time-dependent clamped test on the full
closed cell. The generator is identified by its physical spatial action.
No strong time derivative is required of the adjoint solution. -/
theorem joint_wall_root_linear_balance {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {g : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (q dq A : C(TimeInterval T,CellL2)) (f : ℝ → ℝ → ℝ)
    (rep : ∀ r∈Ioo 0 T.val,ClampedRep (q (projIcc 0 T.val T.property r)) (f r))
    (smooth : ∀ r∈Ioo 0 T.val,ContDiff ℝ 4 (f r))
    (timeTest : ∀ r∈Ioo 0 T.val,HasDerivAt (fun z => q (projIcc 0 T.val T.property z))
      (dq (projIcc 0 T.val T.property r)) r)
    (actual : ∀ (r : ℝ) (_hr : r∈Ioo 0 T.val), let z:=projIcc 0 T.val T.property r
      (A z : ℝ → ℝ) =ᵐ[cellMeasure] pulledPrimal (l (timeReverse T z))
        (d (timeReverse T z)) v e (physicalKSHeightSlope φ hφ (s+(timeReverse T z).val)) (f r)) :
    let θ := projIcc 0 T.val T.property
    inner ℝ (q (terminalTime T)) (W.agePath (terminalTime T))-inner ℝ (q (initialTime T)) g =
      ∫ r in (0:ℝ)..T.val,inner ℝ (dq (θ r)+A (θ r)) (W.agePath (θ r)) := by
  intro θ
  let w := fun r => W.agePath (θ r)
  let B := Real.sqrt (Real.exp (max (1+M) 0*T.val)*‖g‖^2)
  have bound (r : ℝ) : ‖w r‖≤B := by
    refine (W.bound (θ r)).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) (sq_nonneg _)))
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (θ r).property.1).trans
      (mul_le_mul_of_nonneg_left (θ r).property.2 (le_max_right _ _))
  have weak (y : CellL2) : Continuous (fun r => inner ℝ y (w r)) := by
    have co : Continuous (fun r : ℝ => (θ r : TimeInterval T)) := continuous_projIcc
    have H := (W.weakContinuous y).comp co
    change Continuous (fun r => inner ℝ (w r) y) at H
    exact H.congr (fun _ => real_inner_comm _ _)
  have cont (X : C(TimeInterval T,CellL2)) : Continuous (fun z => inner ℝ (X (θ z)) (w z)) :=
    continuous_iff_continuousAt.mpr (fun z => strong_weak_pairing B
      (X.continuous.comp continuous_projIcc).continuousAt (fun y => (weak y).continuousAt) (Eventually.of_forall bound))
  have D (r : ℝ) (hr : r∈Ioo 0 T.val) : HasDerivAt (fun z => inner ℝ (q (θ z)) (w z))
      (inner ℝ (dq (θ r)+A (θ r)) (w r)) r := by
    obtain ⟨G,phys,fix⟩ := joint_wall_root_frozen_test W (q (θ r)) (f r) (rep r hr) (smooth r hr)
    have force : G (θ r)=A (θ r) := Lp.ext ((phys _).trans (actual r hr).symm)
    have der := fix r hr
    rw [force] at der
    rw [inner_add_left]
    exact joint_wall_weak_moving_pair w _ r _ _ B bound (fun x => (weak x).continuousAt) (timeTest r hr) der
  have H := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.property (cont q).continuousOn D
    ((cont (dq+A)).intervalIntegrable ..)).symm
  have h0 : θ 0=initialTime T := projIcc_of_mem T.property ⟨le_rfl,T.property⟩
  have ht : θ T.val=terminalTime T := projIcc_of_mem T.property ⟨T.property,le_rfl⟩
  have start : W.agePath (initialTime T)=g := W.terminal
  simpa only [w,ht,h0,start] using H
end KS.Stability
