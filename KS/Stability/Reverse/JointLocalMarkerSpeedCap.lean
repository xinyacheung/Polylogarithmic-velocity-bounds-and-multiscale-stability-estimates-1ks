import KS.Stability.Reverse.JointLocalFreeFeetTransfer
open Set
namespace KS.Stability

/-- Sharp speed bound of every true finite short-value foot. The competitor
is chosen on the segment from this same foot to the receiver, so boundary
feet need neither a velocity derivative nor any exterior continuation. -/
theorem reverse_joint_local_marker_speed_cap (H : ℝ→ℝ) {a b h L x f : ℝ}
    (hp : 0<h) (mp : 0≤L) (hx : x∈Icc a b) (hf : f∈Icc a b)
    (lip : ∀ y∈Icc a b,∀ z∈Icc a b,|H y-H z|≤L*|y-z|)
    (best : ∀ z∈Icc a b,shallowForesightAction H h x f≤shallowForesightAction H h x z) :
    |(x-f)/h|≤L := by
  let d := |x-f|
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  by_contra! no
  have large : h*L<d := by dsimp only [d]; linarith only [no]
  have dp : 0<d := (mul_nonneg hp.le mp).trans_lt large
  let w := h*L/d
  have wn : 0≤w := div_nonneg (mul_nonneg hp.le mp) dp.le
  have wo : w<1 := (div_lt_one dp).2 large
  have wd : w*d=h*L := div_mul_cancel₀ _ dp.ne'
  let z := (1-w)*x+w*f
  have hz : z∈Icc a b := (convex_Icc a b) hx hf (sub_nonneg.mpr wo.le) wn (by ring)
  have ex : |x-z|=w*d := by
    rw [show x-z=w*(x-f) by dsimp only [z]; ring,abs_mul,abs_of_nonneg wn]
  have ez : |z-f|=(1-w)*d := by
    rw [show z-f=(1-w)*(x-f) by dsimp only [z]; ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr wo.le)]
  have l := (le_abs_self (H z-H f)).trans (lip z hz f hf)
  rw [ez] at l
  have A := best z hz
  dsimp only [shallowForesightAction] at A
  have q : (x-z)^2=(h*L)^2 := by rw [←sq_abs (x-z),ex,wd]
  have qf : (x-f)^2=d^2 := (sq_abs _).symm
  rw [q,qf] at A
  have M := mul_le_mul_of_nonneg_right A (show 0≤2*h by positivity)
  have i1 : d^2/(2*h)*(2*h)=d^2 := div_mul_cancel₀ _ (by positivity)
  have i2 : (h*L)^2/(2*h)*(2*h)=(h*L)^2 := div_mul_cancel₀ _ (by positivity)
  have l' : H z-H f≤L*(d-h*L) := by
    rw [←wd]
    nlinarith only [l]
  nlinarith only [M,i1,i2,mul_le_mul_of_nonneg_right l' (show 0≤2*h by positivity),sq_pos_of_pos (sub_pos.mpr large)]

end KS.Stability
