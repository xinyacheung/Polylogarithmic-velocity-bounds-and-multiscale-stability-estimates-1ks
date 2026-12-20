import KS.Stability.JointWalls.PhysicalEndpointMass
import KS.Stability.JointWalls.WallTransferTimeProfiles
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem joint_wall_physical_multiplier_time {T : ℝ≥0} {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (s : ℝ) (l d : C(ℝ,ℝ)) (sgn : ℝ) (P : ℝ → CellL2)
    (hp : MemLp P 2 (timeMeasure T)) :
    MemLp (fun r => ancestorExp (sgn • ancestorPhysical (jointWallPhysicalAncestor j (s+r)) (l r) (d r)) (P r))
      2 (timeMeasure T) := by
  let θ := projIcc 0 T.val T.property
  let F : TimeInterval T × Icc (0:ℝ) 1 → ℝ × ℝ := fun z => (s+z.1.val,l z.1.val+d z.1.val*z.2.val)
  have xc : Continuous F := by dsimp only [F];fun_prop
  have Bc : Continuous (fun z : ℝ × ℝ => ∑ i,(j i).observe 0 0 z.2 z.1) :=
    continuous_finsetSum _ (fun i _ => (j i).observe_joint_continuous 0 0)
  let q : C(TimeInterval T × Icc (0:ℝ) 1,ℝ) := ⟨fun z => Real.exp (sgn*(∑ i,(j i).observe 0 0 (F z).2 (F z).1)),
    Real.continuous_exp.comp (continuous_const.mul (Bc.comp xc))⟩
  apply (time_multiplier_memLp q.curry P hp).ae_eq
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=T.val))] with r hr
  have rt : (θ r).val=r := congrArg Subtype.val (projIcc_of_mem T.property (mem_Icc_of_Ioc hr))
  change cellMultiplier (q.curry (θ r)) (P r)=cellMultiplier _ (P r)
  apply congrArg (fun c : CellCoeffs => cellMultiplier c (P r))
  ext y
  change Real.exp (sgn*∑ i,(j i).observe 0 0 (l (θ r).val+d (θ r).val*y.val) (s+(θ r).val))=Real.exp (sgn*∑ i,(j i).observe 0 0 (l r+d r*y.val) (s+r))
  rw [rt]
end KS.Stability