import KS.Stability.Reverse.JointLocalFreeFeetTransfer
open Set
namespace KS.Stability

/-- A fixed grid captures the gap on the common physical base slice, between
the two actual incoming rays there. The captured label stays in the finite
permitted birth band; the two earliest feet can lie on its boundary. -/
theorem reverse_joint_local_grid_capture
    {o s L R x y δ τ p q e v w : ℝ} (sp : 0<s) (tp : 0<τ)
    (lo : L≤x-δ-τ*v) (hi : y+δ-τ*w≤R)
    (hL : p-e≤v) (hR : w≤q+e)
    (gap : s<y-x+2*δ+τ*(p-q-2*e)) :
    ∃ j : ℤ, o+j*s ∈ Icc L R ∧ x-δ-τ*v<o+j*s ∧ o+j*s<y+δ-τ*w := by
  let A := x-δ-τ*v
  let B := y+δ-τ*w
  have large : A+s<B := by
    dsimp only [A,B]
    nlinarith only [gap,mul_le_mul_of_nonneg_left hL tp.le,mul_le_mul_of_nonneg_left hR tp.le]
  let r := (A-o)/s
  let j : ℤ := ⌊r⌋+1
  have js : (j:ℝ) = (⌊r⌋:ℝ)+1 := by simp [j]
  have lr := Int.lt_floor_add_one r
  have ur := Int.floor_le r
  have eq : r*s=A-o := div_mul_cancel₀ _ sp.ne'
  have left : A<o+j*s := by rw [js]; nlinarith only [mul_lt_mul_of_pos_right lr sp,eq]
  have right : o+j*s<B := by rw [js]; nlinarith only [mul_le_mul_of_nonneg_right ur sp.le,eq,large]
  exact ⟨j,⟨lo.trans left.le,right.le.trans hi⟩,left,right⟩

end KS.Stability
