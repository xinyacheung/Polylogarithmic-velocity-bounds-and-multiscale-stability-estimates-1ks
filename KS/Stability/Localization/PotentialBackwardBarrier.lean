import KS.Stability.Localization.BurgersContactPrice
open Set
namespace KS.Stability
/-- The lower test furnished by an interior minimum of the penalized
backward action. Both jets belong to the same test and point. -/
theorem local_backward_action_jets (t x s y ε K : ℝ) (st : s<t) (ep : 0<ε) :
    let ψ := fun a b : ℝ => K-((b-x)^2/2+ε)/(t-a)
    let T := -((y-x)^2/2+ε)/(t-s)^2
    let X := -(y-x)/(t-s)
    HasDerivAt (fun a => ψ a y) T s ∧ HasDerivAt (ψ s) X y ∧ T+X^2/2<0 := by
  intro ψ T X
  have n := ne_of_gt (sub_pos.mpr st)
  constructor
  · have den := (hasDerivAt_const s t).sub (hasDerivAt_id s)
    convert (hasDerivAt_const s K).sub ((hasDerivAt_const s ((y-x)^2/2+ε)).div den n) using 1 <;> first | rfl | (dsimp [ψ,T]; ring)
  constructor
  · have num := ((((hasDerivAt_id y).sub_const x).pow 2).div_const 2).add_const ε
    convert (hasDerivAt_const y K).sub (num.div_const (t-s)) using 1 <;> first | rfl | (dsimp [ψ,X]; ring)
  · have eq : T+X^2/2= -ε/(t-s)^2 := by dsimp [T,X]; field_simp; ring
    rw [eq]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr ep) (sq_pos_of_ne_zero n)
end KS.Stability