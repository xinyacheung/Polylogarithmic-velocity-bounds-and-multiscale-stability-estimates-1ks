import KS.Stability.JointWalls.RootStaticGrid
import KS.Stability.Estimates.CanonicalClampedAdjoint
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The clamped root paired with a cutoff solution sees exactly the
adjoint of the product estimated by the actual stopping tree. -/
theorem joint_wall_root_static_grid_adjoint {H : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a l d M : ℝ} (ha : 0<a) (hd : 0<d) {N : ℕ}
    (j : Fin (N+1) → TimeInterval H) (T : Fin N → ℝ≥0)
    (start : j 0=initialTime H) (last : j (Fin.last N)=terminalTime H)
    (clock : ∀ i,(j i.castSucc).val+(T i).val=(j i.succ).val)
    (N₀ : ℝ) (U : (i : Fin N) → CanonicalWallCell φ hφ (a+(j i.castSucc).val) (T i) N₀)
    (static : ∀ i,(U i).l=l ∧ (U i).d=d ∧ (U i).v=0 ∧ (U i).e=0)
    (cap : ∀ t : TimeInterval H,∀ y∈Icc (0:ℝ) 1,deriv (physicalKSHeightSlope φ hφ (a+t.val)) (l+d*y)≤M)
    (g : CellL2) (V : ReverseClampedEvolution φ hφ a (affineWall H l 0) (affineWall H d 0) 0 0 M g) :
    V.agePath (terminalTime H)=(wallForwardNodes (fun i=>(U i).S) (Fin.last N)).adjoint g := by
  let L := affineWall H l 0
  let D := affineWall H d 0
  have width (z : TimeInterval H) : 0<D z := by simpa [D,affineWall] using hd
  apply ext_inner_left ℝ
  intro f
  obtain ⟨W⟩ := actual_clamped_energy_solution φ hφ a ha L D width 0 0 M
    (fun z y hy=>by simpa [L,D,affineWall] using cap z y hy) f
  have Hc := actual_clamped_pair_conserved φ hφ a ha L D width 0 0 M f g W V
  have same := joint_wall_root_static_grid ha hd j T start last clock N₀ U static f W
  have time : timeReverse H (initialTime H)=terminalTime H := Subtype.ext (sub_zero H.val)
  change inner ℝ (W.path (terminalTime H)) g=inner ℝ f (V.agePath (timeReverse H (initialTime H))) at Hc
  rw [same,time,←ContinuousLinearMap.adjoint_inner_right] at Hc
  exact Hc.symm
end KS.Stability