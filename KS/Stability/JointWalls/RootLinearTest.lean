import KS.Stability.Clamped.ReverseEnergy
import KS.Stability.Estimates.StrongWeakPairing
import Mathlib.Analysis.Calculus.Deriv.Slope
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Differentiate a linear pairing of a rough weak path with a moving
strong test. Only the single frozen smooth test enters the weak PDE. -/
theorem joint_wall_weak_moving_pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w q : ℝ → H) (t : ℝ) (dq : H) (a B : ℝ) (bound : ∀ r,‖w r‖≤B)
    (weak : ∀ x,ContinuousAt (fun r => inner ℝ x (w r)) t)
    (htest : HasDerivAt q dq t) (fixed : HasDerivAt (fun r => inner ℝ (q t) (w r)) a t) :
    HasDerivAt (fun r => inner ℝ (q r) (w r)) (inner ℝ dq (w t)+a) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have P := strong_weak_pairing B (hasDerivAt_iff_tendsto_slope.mp htest)
    (fun x => (weak x).tendsto.mono_left nhdsWithin_le_nhds) (Eventually.of_forall bound)
  apply (P.add (hasDerivAt_iff_tendsto_slope.mp fixed)).congr
  intro r
  simp only [slope_def_field,slope_def_module,real_inner_smul_left,inner_sub_left]
  ring

/-- The clamped adjoint's weak equation yields a pointwise physical
generator for every single frozen smooth clamped linear test. -/
theorem joint_wall_root_frozen_test {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {g : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (x : CellL2) (f : ℝ → ℝ) (rep : ClampedRep x f) (hf : ContDiff ℝ 4 f) :
    let θ := projIcc 0 T.val T.property
    ∃ G : C(TimeInterval T,CellL2),
      (∀ t,(G t : ℝ → ℝ) =ᵐ[cellMeasure] pulledPrimal (l (timeReverse T t))
        (d (timeReverse T t)) v e (physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)) f) ∧
      ∀ r∈Ioo 0 T.val,HasDerivAt (fun z => inner ℝ x (W.agePath (θ z)))
        (inner ℝ (G (θ r)) (W.agePath (θ r))) r := by
  intro θ
  obtain ⟨G,actual,eq⟩ := W.equation x f rep hf
  refine ⟨G,actual,?_⟩
  let w := fun r => W.agePath (θ r)
  let F := fun r => inner ℝ (G (θ r)) (w r)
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
  have cont : Continuous F := continuous_iff_continuousAt.mpr (fun z =>
    strong_weak_pairing B (G.continuous.comp continuous_projIcc).continuousAt
      (fun y => (weak y).continuousAt) (Eventually.of_forall bound))
  intro r hr
  have der := intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=r)
    (cont.intervalIntegrable ..) cont.aestronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt
  have D := der.const_add (inner ℝ x g)
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with z hz
  have H := eq (θ z)
  have idz : (θ z).val=z := congrArg Subtype.val (projIcc_of_mem T.property ⟨hz.1.le,hz.2.le⟩)
  rw [idz,←real_inner_comm (W.agePath (θ z)) x,←real_inner_comm g x] at H
  have H' : (∫ r in (0:ℝ)..z,inner ℝ (W.agePath (θ r)) (G (θ r)))=∫ r in (0:ℝ)..z,F r :=
    intervalIntegral.integral_congr (fun _ _ => real_inner_comm _ _)
  rw [H'] at H
  linarith
end KS.Stability