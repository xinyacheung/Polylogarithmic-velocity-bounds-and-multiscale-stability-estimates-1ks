import KS.Stability.Clamped.GreenLower
import KS.Stability.Estimates.WeakPathMeasurable
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}

theorem adjoint_force {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] (A : C(TimeInterval T,H →L[ℝ] H)) (w : ℝ → H)
    (hw : ∀ q,Continuous (fun r => inner ℝ (w r) q)) (B : ℝ) (hb : ∀ r,‖w r‖ ≤ B) :
    let F := fun r => ((A (projIcc 0 T.val T.property r))†) (w r)
    (∀ r,‖F r‖ ≤ ‖A‖*B) ∧ ∀ a b,IntervalIntegrable F volume a b := by
  intro F
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have hn : 0 ≤ ‖A‖ := ((A ⟨0,le_rfl,T.property⟩).opNorm_nonneg).trans (A.norm_coe_le_norm _)
  have bound (r : ℝ) : ‖F r‖ ≤ ‖A‖*B := by
    let t := projIcc 0 T.val T.property r
    change ‖((A t)†) (w r)‖ ≤ _
    exact (((A t)†).le_opNorm _).trans (mul_le_mul (by simpa using A.norm_coe_le_norm t) (hb r) (norm_nonneg _) hn)
  have hW := (measurable_of_weak_continuous w hw).stronglyMeasurable
  have hA : Continuous (fun r : ℝ => (A (projIcc 0 T.val T.property r))†) :=
    ContinuousLinearMap.adjoint.continuous.comp (A.continuous.comp continuous_projIcc)
  have hF : StronglyMeasurable F := (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
    (hA.stronglyMeasurable.prodMk hW)
  refine ⟨bound,fun a b => intervalIntegrable_iff.mpr ?_⟩
  exact Measure.integrableOn_of_bounded (measure_Ioc_lt_top.ne) hF.aestronglyMeasurable (Eventually.of_forall bound)

theorem resolvent_integral_of_dense {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : Type*} (e : Q → H) (he : DenseRange e) (A : ℝ → H →L[ℝ] H) (w : ℝ → H) (z : H) (t : ℝ) (ht : 0 ≤ t)
    (hi : IntervalIntegrable (fun r => ((A r)†) (w r)) volume 0 t)
    (h : ∀ q,inner ℝ z (e q)=∫ r in (0:ℝ)..t,inner ℝ (w r) (A r (e q))) :
    z=∫ r in (0:ℝ)..t,((A r)†) (w r) := by
  let F := fun r => ((A r)†) (w r)
  have H (q : Q) : inner ℝ (e q) z = inner ℝ (e q) (∫ r in (0:ℝ)..t,F r) := by
    rw [real_inner_comm z,h,intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht,
      ← integral_inner (𝕜 := ℝ) (hi.1) (e q)]
    apply integral_congr_ae; apply Eventually.of_forall; intro r
    exact (ContinuousLinearMap.adjoint_inner_left (A r) _ _).symm.trans (real_inner_comm _ _)
  have HH := he.induction_on (p := fun y => inner ℝ y z = inner ℝ y (∫ r in (0:ℝ)..t,F r))
    (z-∫ r in (0:ℝ)..t,F r) (isClosed_eq (by fun_prop) (by fun_prop)) H
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_right,HH,sub_self]

end KS.Stability
