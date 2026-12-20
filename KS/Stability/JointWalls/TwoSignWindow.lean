import KS.Stability.JointWalls.WeightedMotherSlots
import KS.Stability.Clamped.ReverseMovingMotherMemLp
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Add the two actual age-window inequalities while retaining both endpoint
energies. Their common time exponent appears just once. -/
theorem joint_wall_two_sign_window {T : ℝ≥0}
    (B : TimeInterval T → C(ℝ,ℝ)) (hB : Continuous (fun z : TimeInterval T × ℝ => B z.1 z.2))
    (a₁ a₂ β d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (k rate : ℝ)
    (p dp z : ℝ → CellL2) (hp : MemLp p 2 (timeMeasure T))
    (hdp : MemLp dp 2 (timeMeasure T)) (hz : MemLp z 2 (timeMeasure T)) :
    let θ := projIcc 0 T.val T.property
    let L := fun r => normalizedAffineTilt (β (θ r)) (-(a₁ (θ r)))
    let R := fun r => normalizedAffineTilt (-(β (θ r))) (-(a₂ (θ r)))
    let E := fun r (A : C(ℝ,ℝ)) (u : CellL2) =>
      roughCellPair (fun y => Real.exp (2*(B (θ r) y+A y))) u u
    let F := fun r (A : C(ℝ,ℝ)) => (k^4*E r A (p r)+(d (θ r))⁻¹^2*E r A (dp r)+(d (θ r))⁻¹^4*E r A (z r))/16
    let J := fun r => (motherJetNorm (L r) (R r) (d (θ r)) k
      (ancestorExp (B (θ r)) (p r)) (ancestorExp (B (θ r)) (dp r)) (ancestorExp (B (θ r)) (z r)))^2
    let e := fun r => E r (L r) (p r)+E r (R r) (p r)
    (∀ S∈({L,R}:Set (ℝ → C(ℝ,ℝ))),IntervalIntegrable (fun r => F r (S r)) volume 0 T.val ∧
      E T.val (S T.val) (p T.val)+(∫ r in 0..T.val,F r (S r))≤E 0 (S 0) (p 0)*Real.exp rate) →
    IntervalIntegrable J volume 0 T.val ∧ e T.val+(∫ r in 0..T.val,J r)/96≤e 0*Real.exp rate := by
  intro θ L R E F J e pay
  let c : C(TimeInterval T × Icc (0:ℝ) 1,ℝ) := ⟨fun z => Real.exp (B z.1 z.2.val),
    Real.continuous_exp.comp (hB.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))⟩
  have wt (u : ℝ → CellL2) (hu : MemLp u 2 (timeMeasure T)) :
      MemLp (fun r => ancestorExp (B (θ r)) (u r)) 2 (timeMeasure T) :=
    time_multiplier_memLp c.curry u hu
  have mem := time_moving_mother_memLp a₁ a₂ β d hd k _ _ _ (wt p hp) (wt dp hdp) (wt z hz)
  have iJ : IntervalIntegrable J volume 0 T.val := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mpr mem.integrable_sq
  obtain ⟨iL,lh⟩ := pay L (by simp)
  obtain ⟨iR,rh⟩ := pay R (by simp)
  have bound := intervalIntegral.integral_mono_on T.property iJ ((iL.add iR).const_mul 96)
    (fun r _ => joint_wall_weighted_mother_slots (B (θ r)) (L r) (R r) (d (θ r)) k (p r) (dp r) (z r))
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_add iL iR] at bound
  refine ⟨iJ,?_⟩
  dsimp only [e]
  linarith only [bound,lh,rh]
end KS.Stability