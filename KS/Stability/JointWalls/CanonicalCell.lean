import KS.Stability.JointWalls.Partition
import KS.Stability.Estimates.CanonicalClampedAdjoint
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Each layer and time cell has a single canonical linear operator. Its
two endpoint identifications hold for every forward and reverse datum. -/
structure CanonicalWallCell (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (s : ℝ) (T : ℝ≥0) (M : ℝ) where
  l : ℝ
  d : ℝ
  v : ℝ
  e : ℝ
  S : WallOp
  W : (f : CellL2) → ClampedEvolution φ hφ s (affineWall T l v) (affineWall T d e) v e M f
  V : (g : CellL2) → ReverseClampedEvolution φ hφ s (affineWall T l v) (affineWall T d e) v e M g
  forward : ∀ f,(W f).path (terminalTime T)=S f
  reverse : ∀ g,(V g).physicalPath (initialTime T)=ContinuousLinearMap.adjoint S g

theorem joint_wall_canonical_cell (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (T : ℝ≥0) (l d v e M : ℝ) (hs : 0<s) (width : ∀ t,0<affineWall T d e t)
    (cap : ∀ t : TimeInterval T,∀ y∈Icc (0:ℝ) 1,deriv (physicalKSHeightSlope φ hφ (s+t.val))
      (affineWall T l v t+affineWall T d e t*y)≤M) :
    ∃ U : CanonicalWallCell φ hφ s T M,U.l=l ∧ U.d=d ∧ U.v=v ∧ U.e=e := by
  classical
  obtain ⟨S,hW,hV,_⟩ := canonical_clamped_adjoint φ hφ s hs _ _ width v e M cap
  let W := fun (f : CellL2) => Classical.choice
    (actual_clamped_energy_solution φ hφ s hs _ _ width v e M cap f)
  let V := fun (g : CellL2) => Classical.choice
    (reverse_clamped_energy_solution φ hφ s hs _ _ width v e M cap g)
  exact ⟨⟨l,d,v,e,S,W,V,fun f => (hW f (W f)).symm,fun g => (hV g (V g)).symm⟩,rfl,rfl,rfl,rfl⟩
end KS.Stability