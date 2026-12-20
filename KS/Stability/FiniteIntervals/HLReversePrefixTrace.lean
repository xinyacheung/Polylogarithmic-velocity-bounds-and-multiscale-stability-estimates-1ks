import KS.Stability.FiniteIntervals.HLSignedEndpoint
import KS.Stability.JointWalls.GraphTimeData
import KS.Stability.JointWalls.GraphInitialMass
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Close any signed interior balance for the actual un-tilted ancestor
norm with the physical weak end trace and the prescribed strong datum. -/
theorem finite_HL_reverse_prefix_trace {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {T : ℝ≥0} {n : ℕ} {M : ℝ} {f : CellL2} (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (s left width v e : ℝ)
    (W : ReverseClampedEvolution φ hφ s (affineWall T left v) (affineWall T width e) v e M f)
    (sp : 0<s) (wide : ∀ t : TimeInterval T,0<affineWall T width e t)
    (F : ℝ → ℝ) (iF : IntervalIntegrable F volume 0 T.val) :
    let θ:=projIcc 0 T.val T.property
    let q:=actualAncestorReverseWeight j s T.val left width v e
    let E:=fun r=>roughCellPair (fun y=>q (r,y)) (W.agePath (θ r)) (W.agePath (θ r))
    (∀ a h,0<a → a<h → h<T.val → E h-E a≤∫ r in a..h,F r) →
    ∀ b∈Icc (0:ℝ) T.val,E b-E 0≤∫ r in 0..b,F r := by
  intro θ q E pay b hb
  obtain ⟨⟨U,weak,norm⟩,_,_,_⟩:=joint_wall_graph_time_data W sp wide j left width 0 0 0 0
  have init:=joint_wall_graph_initial_mass W sp wide j left width 0 0 0 0
  let EE:=fun r=>‖U r‖^2
  have ini : ContinuousAt EE 0 := by
    have eq := funext norm
    dsimp only [EE]
    rw [eq]
    exact init
  have eq (r : ℝ) (hr : r∈Icc (0:ℝ) T.val) : EE r=E r := by
    rw [show EE r=‖U r‖^2 from rfl,norm]
    simp only [E,q,actualAncestorReverseWeight,jointAncestorDaviesPotential,zero_mul,add_zero]
    rw [congrArg Subtype.val (projIcc_of_mem T.property hr)]
  have sub : uIcc (0:ℝ) b ⊆ uIcc 0 T.val := by rw [uIcc_of_le hb.1,uIcc_of_le T.property];exact Icc_subset_Icc_right hb.2
  have closed:=finite_HL_signed_endpoint U F hb.1 weak ini (iF.mono_set sub) (by
    intro a h a0 ah hT
    change EE h-EE a≤_
    rw [eq h ⟨a0.le.trans ah.le,hT.le.trans hb.2⟩,eq a ⟨a0.le,ah.le.trans (hT.le.trans hb.2)⟩]
    exact pay a h a0 ah (hT.trans_le hb.2))
  change EE b-EE 0≤_ at closed
  rwa [eq b hb,eq 0 ⟨le_rfl,T.property⟩] at closed
end KS.Stability
