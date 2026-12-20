import KS.Stability.JointWalls.LeafShell
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- The two reverse-age profiles evaluate to physical linear distances
from the two transported receiver edges on every leaf of the partition. -/
theorem joint_wall_tilt_geometry (T : ℝ≥0) (s l d v e o₁ o₂ u κ r x : ℝ)
    (hr : r∈Icc 0 T.val) (hd : 0<d+e*r) :
    let age := (timeReverse T (projIcc 0 T.val T.property r)).val
    let A₁ := κ*(l-(o₁+u*s)+(v-u)*T.val)
    let A₂ := -κ*(l-(o₂+u*s)+(v-u)*T.val)
    let B := -κ*(v-u)
    let C := κ*(d+e*T.val)
    let D := -κ*e
    let y := (x-(l+v*r))/(d+e*r)
    normalizedAffineTilt (C+D*age) (-(A₁+B*age)) y=κ*(x-(o₁+u*(s+r))) ∧
    normalizedAffineTilt (-(C+D*age)) (-(A₂-B*age)) y= -κ*(x-(o₂+u*(s+r))) := by
  intro age A₁ A₂ B C D y
  have ht : age=T.val-r := by
    change T.val-(projIcc 0 T.val T.property r).val=T.val-r
    rw [projIcc_of_mem T.property hr]
  change (C+D*age)*y-(-(A₁+B*age))=_ ∧ (-(C+D*age))*y-(-(A₂-B*age))=_
  rw [ht]
  dsimp only [A₁,A₂,B,C,D,y]
  constructor <;> field_simp [hd.ne'] <;> ring

/-- The shell begins at physical distance w from the centre. Keeping both
receiver edges inside radius h gives the indicated lower tilt uniformly. -/
theorem joint_wall_shell_distance (x o o₁ o₂ u t κ w h : ℝ) (hk : 0≤κ)
    (upper : o₁≤o+h) (lower : o-h≤o₂) (active : w≤|x-(o+u*t)|) :
    κ*(w-h)≤κ*(x-(o₁+u*t)) ∨ κ*(w-h)≤ -κ*(x-(o₂+u*t)) := by
  rcases le_abs.mp active with hi|lo
  · exact Or.inl (mul_le_mul_of_nonneg_left (by linarith only [hi,upper]) hk)
  · right
    rw [neg_mul,←mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith only [lo,lower]) hk
end KS.Stability