import KS.Stability.JointWalls.RootClock
import KS.Stability.Clamped.ReverseZeroExtensionC1
import KS.Stability.JointWalls.WallProfileTimeDerivative
import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedContinuity
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffFamily
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
private theorem root_lift_spacetime_test (H : ℝ≥0) (F D : ℝ → ℝ → ℝ)
    (cf : Continuous (fun p : TimeInterval H × Icc (0:ℝ) 1=>F p.1.val p.2.val))
    (cd : Continuous (fun p : TimeInterval H × Icc (0:ℝ) 1=>D p.1.val p.2.val))
    (der : ∀ r∈Ioo 0 H.val,∀ y : Icc (0:ℝ) 1,HasDerivAt (fun z=>F z y.val) (D r y.val) r) :
    let θ := projIcc 0 H.val H.property
    ∃ B C : C(TimeInterval H,CellCoeffs),
      (∀ r (y : Icc (0:ℝ) 1),B r y=F r.val y ∧ C r y=D r.val y) ∧
      ∀ r∈Ioo 0 H.val,HasDerivAt (fun z => coeffToCell (B (θ z))) (coeffToCell (C (θ r))) r := by
  intro θ
  let B0 : C(TimeInterval H × Icc (0:ℝ) 1,ℝ) := ⟨_,cf⟩
  let C0 : C(TimeInterval H × Icc (0:ℝ) 1,ℝ) := ⟨_,cd⟩
  refine ⟨B0.curry,C0.curry,fun _ _=>⟨rfl,rfl⟩,?_⟩
  let B := fun z : ℝ => B0.curry (θ z)
  let C := fun z : ℝ => C0.curry (θ z)
  have θz (a : ℝ) (ha : a∈Ioo 0 H.val) : (θ a).val=a :=
    congrArg Subtype.val (projIcc_of_mem H.property ⟨ha.1.le,ha.2.le⟩)
  have point (r : ℝ) (hr : r∈Ioo 0 H.val) (y : Icc (0:ℝ) 1) :
      HasDerivAt (fun z => B z y) (C r y) r := by
    change HasDerivAt (fun z => F (θ z).val y.val) (D (θ r).val y.val) r
    rw [θz r hr]
    apply (der r hr y).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with z hz
    rw [θz z hz]
  intro r hr
  have normD := wall_profile_time_derivative B C 0 H.val r hr (C0.curry.continuous.comp continuous_projIcc) point
  exact coeffToCell.hasFDerivAt.comp_hasDerivAt r normD
set_option maxHeartbeats 150000 in
/-- The actual regularized cutoff has a strong L² time derivative in
terminal age on any positive elapsed subwindow. Spatial coordinates belong
to the same fixed clamped root as the generator test. -/
theorem IsPhysicalLinearizedHeight.root_static_time (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0<s) (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) (realρ : ∀ y,(ρ y).im=0)
    (δ H : ℝ≥0) (hδ : 0<δ) (endt : δ+H≤T) (R : ℝ) (hR : 0<R) :
    let τ := fun r : ℝ => (s:ℝ)+(δ:ℝ)+(H:ℝ)-r
    let x := fun y : ℝ => -3*R+6*R*y
    let χ := physicalLinearizedHeightCutoff R
    let κ := centeredLinearizedHeightKernel ρ
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P κ
    let F := fun r y => χ (x y)*V (τ r) (x y)
    let D := fun r y => -(χ (x y)*(linearizedHeightWeakRHS φ hφ s T P (κ (x y)) (τ r-s)).re)
    let θ := projIcc 0 H.val H.property
    ∃ B C : C(TimeInterval H,CellCoeffs),
      (∀ r (y : Icc (0:ℝ) 1),B r y=F r.val y ∧ C r y=D r.val y) ∧
      ∀ r∈Ioo 0 H.val,HasDerivAt (fun z => coeffToCell (B (θ z))) (coeffToCell (C (θ r))) r := by
  intro τ x χ κ V F D θ
  have cap : (δ:ℝ)+(H:ℝ)≤T := endt
  have δT : δ≤T := (le_add_of_nonneg_right (show (0:ℝ≥0)≤H from bot_le)).trans endt
  obtain ⟨cV,cD⟩ := hP.regularized_kernel_joint_continuity φ hφ s T δ hs hδ δT P₀ P ρ hc realρ
    (l:=-3*R) (r:=3*R) (by linarith only [hR])
  let m := fun p : TimeInterval H × Icc (0:ℝ) 1 => (τ p.1.val,x p.2.val)
  have cm : Continuous m := by dsimp [m,τ,x];fun_prop
  have inside (p : TimeInterval H × Icc (0:ℝ) 1) :
      m p∈Icc ((s:ℝ)+(δ:ℝ)) ((s:ℝ)+(T:ℝ)) ×ˢ Icc (-3*R) (3*R) := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp only [m,τ,x]
    · exact (joint_wall_root_clock s.val δ.val H.val T.val p.1.val hs δ.property p.1.property.1 p.1.property.2 cap).2.1
    · exact (joint_wall_root_clock s.val δ.val H.val T.val p.1.val hs δ.property p.1.property.1 p.1.property.2 cap).2.2.1
    · nlinarith only [mul_nonneg hR.le p.2.property.1]
    · nlinarith only [mul_nonneg hR.le (sub_nonneg.mpr p.2.property.2)]
  have cut : Continuous (fun p : TimeInterval H × Icc (0:ℝ) 1 => χ (x p.2.val)) :=
    (physicalLinearizedHeightCutoff_smooth R).continuous.comp cm.snd
  have vv := cV.comp_continuous (f:=m) cm inside
  have rr := cD.comp_continuous (f:=m) cm inside
  dsimp only [Function.comp_def,m] at vv rr
  have cf : Continuous (fun p : TimeInterval H × Icc (0:ℝ) 1=>F p.1.val p.2.val) := by
    simpa only [F,V,κ,Pi.mul_def] using cut.mul vv
  have cd : Continuous (fun p : TimeInterval H × Icc (0:ℝ) 1=>D p.1.val p.2.val) := by
    simpa only [D,κ,Pi.neg_def,Pi.mul_def] using (cut.mul rr).neg
  refine root_lift_spacetime_test H F D cf cd ?_
  intro z _ y
  have ht : HasDerivAt τ (-1) z := by
    change HasDerivAt (fun z : ℝ => (s:ℝ)+(δ:ℝ)+(H:ℝ)-z) (-1) z
    simpa only [zero_sub,Pi.sub_def,id_eq] using (hasDerivAt_const z ((s:ℝ)+(δ:ℝ)+(H:ℝ))).sub (hasDerivAt_id z)
  have d0 := (hasDerivAt_linearizedHeightRegularizedValue φ hφ s T P₀ P κ (τ z) (x y.val)).comp z ht
  have d1 := d0.const_mul (χ (x y.val))
  simpa only [F,D,V,Function.comp_def,mul_neg_one,mul_neg,mul_one] using d1
end KS.Stability