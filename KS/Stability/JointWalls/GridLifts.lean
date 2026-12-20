import KS.Stability.JointWalls.PhysicalLift
import KS.Stability.Estimates.NearGridChildGeometry
import KS.Stability.Estimates.MotherGridInactive
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- The receiving cell fixes the travelling centre at time b. Both source
and receiver lifts use their own actual wall charts. -/
theorem joint_wall_grid_lifts (lc dc lm dm : ℝ → ℝ) (a b base vm u L W : ℝ) (i j : ℤ)
    (ab : a≤b) (hL : 0<L) (hW : 0<W) (cell : 4*L≤W) (move : |u-vm| *(b-a)≤W/4)
    (close : (i-j).natAbs≤1) (p g : CellL2)
    (ps : ∀ᵐ z ∂cellMeasure,z∉motherGridCell (lm a) (dm a) (base+vm*a) L j → p z=0)
    (gs : ∀ᵐ z ∂cellMeasure,z∉motherGridCell (lm b) (dm b) (base+vm*b) L i → g z=0) :
    let o := base+(i:ℝ)*L+L/2+(vm-u)*b
    let A := fun t => wallCoordinateTransfer (lc t) (dc t) (lm t) (dm t)
    (∀ t∈Icc a b,0<dm t ∧ 0<dc t) →
    (∀ t∈Icc a b,lc t=max (lm t) (o+u*t-3*W) ∧ lc t+dc t=min (lm t+dm t) (o+u*t+3*W)) →
    (∃ x : CellL2,A a x=p ∧ ‖x‖=‖p‖ ∧
      ∀ᵐ z ∂cellMeasure,z∉{z : ℝ | |lc a+dc a*z-(o+u*a)|<W} → x z=0) ∧
    ∃ y : CellL2,A b y=g ∧ ‖y‖=‖g‖ ∧
      ∀ᵐ z ∂cellMeasure,z∉{z : ℝ | |lc b+dc b*z-(o+u*b)|<W/2} → y z=0 := by
  intro o A wide clip
  have move' : |(u-vm)*(b-a)|≤W/4 := by simpa only [abs_mul,abs_of_nonneg (sub_nonneg.mpr ab)] using move
  have G := near_grid_child_geometry (base+vm*a) 0 u vm 1 W L (b-a) i j zero_lt_one hW hL
    (by simpa only [one_mul] using cell) (by simpa only [one_mul] using move') close
  dsimp only at G
  simp only [zero_add,one_mul,div_one] at G
  have oa : base+vm*a+(i:ℝ)*L+L/2+vm*(b-a)-u*(b-a)=o+u*a := by dsimp [o]; ring
  rw [oa] at G
  have h0 := clip a ⟨le_rfl,ab⟩
  have hb := clip b ⟨ab,le_rfl⟩
  have pos0 := wide a ⟨le_rfl,ab⟩
  have posb := wide b ⟨ab,le_rfl⟩
  constructor
  · apply joint_wall_physical_lift (lc a) (dc a) (lm a) (dm a) (o+u*a) W (3*W/4) W pos0.2 pos0.1 h0.1 h0.2
      (by linarith) (by linarith) _ _ p ps
    intro z hz
    exact G.1 _ ⟨hz.1,hz.2.le⟩
  · apply joint_wall_physical_lift (lc b) (dc b) (lm b) (dm b) (o+u*b) W (W/4) (W/2) posb.2 posb.1 hb.1 hb.2
      (by linarith) (by linarith) _ _ g gs
    intro z hz
    have H := G.2 (lm b+dm b*z-u*(b-a)) (by
      have hh : base+vm*b+(i:ℝ)*L≤lm b+dm b*z ∧ lm b+dm b*z<base+vm*b+((i:ℝ)+1)*L := hz
      exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩)
    convert H using 2; ring
end KS.Stability