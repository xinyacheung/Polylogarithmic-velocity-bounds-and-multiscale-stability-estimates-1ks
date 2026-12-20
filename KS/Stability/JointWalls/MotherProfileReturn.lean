import KS.Stability.JointWalls.WeightedTubeProfiles
import KS.Stability.JointWalls.PhysicalRawNorm
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
namespace JointWallLeaf
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ} (P : JointWallLeaf φ hφ Mc Mm)
/-- The returned mother graph is exactly the chronological norm used by
the true moving cutoff commutator. Both edges share the same ancestor. -/
theorem weighted_mother_profile_eq (Anc : ℝ → C(ℝ,ℝ)) (o₁ o₂ u κ k : ℝ) :
    let T := P.duration
    let θ := projIcc 0 T.val T.property
    let Z := timeReflection T.val (timeExtend P.V.ageCurvature)
    (fun r => (P.weightedMother Anc o₁ o₂ u κ k r)^2)=ᵐ[timeMeasure T]
      fun r => jointWallRawMother (Anc (P.start+(θ r).val)) (affineWall T P.lm P.vm (θ r)) (affineWall T P.dm P.em (θ r))
        (P.start+(θ r).val) o₁ o₂ u κ k (P.V.physicalPath (θ r)) (cellVolterra (Z r)) (Z r) := by
  intro T θ Z
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=T.val))] with r hr
  have t : (θ r).val=r := congrArg Subtype.val (projIcc_of_mem T.property (mem_Icc_of_Ioc hr))
  have age : (timeReverse T (θ r)).val=T.val-r := by change T.val-(θ r).val=T.val-r;rw [t]
  dsimp only [weightedMother,jointWallRawMother,movingWall,affineWall,ContinuousMap.coe_mk]
  change (motherJetNorm (normalizedAffineTilt _ _) (normalizedAffineTilt _ _)
    (P.dm+P.em*(θ r).val) k _ _ _)^2=(motherJetNorm (normalizedAffineTilt _ _) (normalizedAffineTilt _ _)
    (P.dm+P.em*(θ r).val) k _ _ _)^2
  rw [age,t]
  congr 3 <;> ring
end JointWallLeaf
end KS.Stability