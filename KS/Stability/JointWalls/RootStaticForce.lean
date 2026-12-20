import KS.Stability.JointWalls.RootClock
import KS.Stability.JointWalls.RootStaticPrimal
import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedWindowL2
import KS.Stability.Clamped.AdjointCurve
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 270000 in
/-- Strong continuity of the true pulled primal force on a clamped root.
All fourth derivatives are spatial derivatives of the regularized solution. -/
theorem IsPhysicalLinearizedHeight.root_static_force (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0<s) (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) (δ H : ℝ≥0) (endt : δ+H≤T)
    (R : ℝ) (hR : 0<R) :
    let τ := fun r : TimeInterval H => (s:ℝ)+(δ:ℝ)+(H:ℝ)-r.val
    let x := fun y : ℝ => -3*R+6*R*y
    let χ := physicalLinearizedHeightCutoff R
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    ∃ A : C(TimeInterval H,CellL2),∀ r,(A r : ℝ → ℝ) =ᵐ[cellMeasure] fun y =>
      pulledPrimal (-3*R) (6*R) 0 0 (physicalKSHeightSlope φ hφ (τ r)) (fun b=>χ (x b)*V (τ r) (x b)) y := by
  intro τ x χ V
  have cap : (δ:ℝ)+(H:ℝ)≤T := endt
  have elapsed (r : TimeInterval H) : τ r-s∈Icc 0 T.val := by
    exact (joint_wall_root_clock s.val δ.val H.val T.val r.val hs δ.property r.property.1 r.property.2 cap).2.2.2
  let m := fun p : TimeInterval H × ℝ => (τ p.1,x p.2)
  have cm : Continuous m := by dsimp [m,τ,x];fun_prop
  let J := fun n (p : TimeInterval H × ℝ) => iteratedDeriv n (V (τ p.1)) (x p.2)
  have jc (n : ℕ) : Continuous (J n) := by
    have Hc := (hP.regularized_jet_joint_continuous φ hφ s T P₀ P ρ hc n).comp cm
    apply Hc.congr
    intro p
    have idg : (projIcc 0 T.val T.property (τ p.1-s):ℝ)=τ p.1-s :=
      congrArg Subtype.val (projIcc_of_mem T.property (elapsed p.1))
    change iteratedDeriv n (V (s+(projIcc 0 T.val T.property (τ p.1-s):ℝ))) (x p.2)=J n p
    rw [idg,show (s:ℝ)+(τ p.1-s)=τ p.1 by ring]
  let U := fun p : TimeInterval H × ℝ => physicalKSHeightSlope φ hφ (τ p.1) (x p.2)
  have uc : Continuous U := by
    have Hc : ContinuousOn (Function.uncurry (physicalKSHeightSlope φ hφ)) (Ioi (0:ℝ) ×ˢ univ) :=
      continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ 1 (by norm_num)))
    have inside (p : TimeInterval H × ℝ) : m p∈Ioi (0:ℝ) ×ˢ univ := ⟨(joint_wall_root_clock s.val δ.val H.val T.val p.1.val hs δ.property p.1.property.1 p.1.property.2 cap).1,mem_univ _⟩
    have composed := Hc.comp_continuous (f:=m) cm inside
    simpa only [U,m,Function.comp_def,Function.uncurry] using composed
  let E := fun p : TimeInterval H × ℝ => linearizedHeightCutoffSource χ (V (τ p.1)) (physicalKSHeightSlope φ hφ (τ p.1)) (x p.2)
  have ck (n : ℕ) (hn : n≤4) : Continuous (fun p : TimeInterval H × ℝ => iteratedDeriv n χ (x p.2)) :=
    ((physicalLinearizedHeightCutoff_smooth R).continuous_iteratedDeriv n (by exact_mod_cast hn)).comp cm.snd
  have c1 := ck 1 (by decide)
  have j1 := jc 1
  have j0 := jc 0
  simp only [iteratedDeriv_one,iteratedDeriv_zero,J] at c1 j1 j0
  have ec : Continuous E :=
    ((((continuous_const.mul c1).mul (jc 3)).add ((continuous_const.mul (ck 2 (by decide))).mul (jc 2))).add
      (((continuous_const.mul (ck 3 (by decide))).add (continuous_const.mul c1)).mul j1)).add
        ((((ck 4 le_rfl).add (ck 2 (by decide))).add (uc.mul c1)).mul j0)
  let Z := fun p : TimeInterval H × ℝ => χ (x p.2)*(-J 4 p-J 2 p-U p*deriv (V (τ p.1)) (x p.2))-E p
  have zc : Continuous Z :=
    ((physicalLinearizedHeightCutoff_smooth R).continuous.comp cm.snd).mul (((jc 4).neg.sub (jc 2)).sub (uc.mul j1)) |>.sub ec
  obtain ⟨A,rep⟩ := cell_curve (⟨Z,zc⟩ : C(TimeInterval H × ℝ,ℝ))
  refine ⟨A,fun r => (rep r).trans (Eventually.of_forall (fun y => ?_))⟩
  let v : TimeInterval T := ⟨τ r-s,elapsed r⟩
  have sv : (s:ℝ)+v.val=τ r := by dsimp only [v];ring
  have cV := hP.regularizedValue_contDiff_four φ hφ s T P₀ P ρ hc v
  rw [sv] at cV
  let X := fun b => χ b*V (τ r) b
  have cX : ContDiff ℝ 4 X := (physicalLinearizedHeightCutoff_smooth R).mul cV
  have act := joint_wall_static_primal_profile (-3*R) (6*R) (by linarith) (physicalKSHeightSlope φ hφ (τ r)) X cX y
  have split := linearizedHeightCutoffSource_eq χ (V (τ r)) (physicalKSHeightSlope φ hφ (τ r)) (physicalLinearizedHeightCutoff_smooth R) cV (x y)
  change Z (r,y)=pulledPrimal (-3*R) (6*R) 0 0 _ (fun b=>X (x b)) y
  rw [act]
  change χ (x y)*(-iteratedDeriv 4 (V (τ r)) (x y)-iteratedDeriv 2 (V (τ r)) (x y)-
    physicalKSHeightSlope φ hφ (τ r) (x y)*deriv (V (τ r)) (x y))-E (r,y)=_
  exact sub_eq_iff_eq_add.mpr split
end KS.Stability