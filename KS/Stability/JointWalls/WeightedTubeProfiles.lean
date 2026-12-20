import KS.Stability.JointWalls.PhysicalMultiplierTime
import KS.Stability.JointWalls.WeightedTubeEndpoint
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
namespace JointWallLeaf
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ} (P : JointWallLeaf φ hφ Mc Mm)
theorem weighted_tube_profiles {n : ℕ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (o₁ o₂ u κ k : ℝ) (hp : ∀ t : TimeInterval P.duration,0<affineWall P.duration P.dm P.em t ∧ 0<affineWall P.duration P.dc P.ec t) :
    MemLp (P.weightedChild (jointWallPhysicalAncestor j)) 2 (timeMeasure P.duration) ∧
      MemLp (P.weightedMother (jointWallPhysicalAncestor j) o₁ o₂ u κ k) 2 (timeMeasure P.duration) := by
  let T := P.duration
  let θ := projIcc 0 T.val T.property
  let dc := movingWall P.dc P.ec
  let lc := movingWall P.lc P.vc
  let dm := movingWall P.dm P.em
  let lm := movingWall P.lm P.vm
  let Ac := fun r => ancestorPhysical (jointWallPhysicalAncestor j (P.start+r)) (lc r) (dc r)
  let Am := fun r => ancestorPhysical (jointWallPhysicalAncestor j (P.start+r)) (lm r) (dm r)
  have hc (X : ℝ → CellL2) (hX : MemLp X 2 (timeMeasure T)) :
      MemLp (fun r => ancestorExp (-(Ac r)) (X r)) 2 (timeMeasure T) := by
    simpa only [neg_one_smul] using joint_wall_physical_multiplier_time j P.start lc dc (-1) X hX
  have hm (X : ℝ → CellL2) (hX : MemLp X 2 (timeMeasure T)) :
      MemLp (fun r => ancestorExp (Am r) (X r)) 2 (timeMeasure T) := by
    simpa only [one_smul] using joint_wall_physical_multiplier_time j P.start lm dm 1 X hX
  constructor
  · let c : C(TimeInterval T,ℝ) := ⟨fun t => (dc t.val)⁻¹,(dc.continuous.comp continuous_subtype_val).inv₀ (fun t => (hp t).2.ne')⟩
    let a := fun r => ancestorExp (-(Ac r)) (P.W.path (θ r))
    let b := fun r => ancestorExp (-(Ac r)) (cellVolterra (P.W.curvature r))
    let z := fun r => ancestorExp (-(Ac r)) (P.W.curvature r)
    have h₀ := hc _ (actual_clamped_path_memLp P.W)
    have h₁ := hc _ (time_volterra_memLp _ (Lp.memLp P.W.curvature))
    have h₂ := hc _ (Lp.memLp P.W.curvature)
    have H := (h₀.norm.add (time_continuous_scalar_memLp c _ h₁.norm)).add (time_continuous_scalar_memLp (c^2) _ h₂.norm)
    convert H using 1
    funext r
    change ‖a r‖+‖b r‖/dc (θ r).val+‖z r‖/(dc (θ r).val)^2=‖a r‖+(dc (θ r).val)⁻¹*‖b r‖+((dc (θ r).val)⁻¹)^2*‖z r‖
    simp only [div_eq_mul_inv,inv_pow];ring
  · let t := fun z : TimeInterval T => (timeReverse T z).val
    let a₁ : C(TimeInterval T,ℝ) := ⟨fun z => κ*(P.lm-(o₁+u*P.start)+(P.vm-u)*T.val)+(-κ*(P.vm-u))*t z,by dsimp only [t];fun_prop⟩
    let a₂ : C(TimeInterval T,ℝ) := ⟨fun z => -κ*(P.lm-(o₂+u*P.start)+(P.vm-u)*T.val)-(-κ*(P.vm-u))*t z,by dsimp only [t];fun_prop⟩
    let β : C(TimeInterval T,ℝ) := ⟨fun z => κ*(P.dm+P.em*T.val)+(-κ*P.em)*t z,by dsimp only [t];fun_prop⟩
    have hz := reverse_physical_curvature_memLp P.V
    exact time_moving_mother_memLp a₁ a₂ β (affineWall T P.dm P.em) (fun t => (hp t).1) k _ _ _
      (hm _ (reverse_physical_path_memLp P.V)) (hm _ (time_volterra_memLp _ hz)) (hm _ hz)
end JointWallLeaf
end KS.Stability