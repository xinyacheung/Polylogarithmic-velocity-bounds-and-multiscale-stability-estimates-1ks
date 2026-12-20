import KS.Stability.Localization.BurgersContactPrice
open Set
namespace KS.Stability
/-- Bottom and lateral competitors that are within one of the minimum
have a common travel time on an interior receiver. -/
theorem local_action_late_time (t s x y a d O : ℝ)
    (ts : 0<t-s) (dp : 0<d) (op : 0<O)
    (bd : a≤t-s ∨ d≤|x-y|) (cheap : (x-y)^2/(2*(t-s))≤O) :
    min a (d^2/(2*O))≤t-s := by
  rcases bd with ha|hd
  · exact (min_le_left _ _).trans ha
  · apply (min_le_right _ _).trans
    apply (div_le_iff₀ (by positivity : 0<2*O)).mpr
    have hh := (div_le_iff₀ (by positivity : 0<2*(t-s))).mp cheap
    have sq := mul_self_le_mul_self dp.le hd
    rw [←sq_abs (x-y)] at hh
    nlinarith only [hh,sq]
/-- The same boundary competitor prices both receivers. -/
theorem local_action_competitor_move (t s x y z τ D : ℝ)
    (tp : 0<τ) (ts : τ≤t-s) (diam : |x-y|≤D) :
    (z-y)^2/(2*(t-s))-(x-y)^2/(2*(t-s))≤(D*|z-x|+|z-x|^2/2)/τ := by
  have sp := tp.trans_le ts
  have m := mul_le_mul_of_nonneg_right diam (abs_nonneg (z-x))
  have p := le_abs_self ((x-y)*(z-x))
  rw [abs_mul] at p
  have f : (z-y)^2/(2*(t-s))-(x-y)^2/(2*(t-s))=
      ((x-y)*(z-x)+(z-x)^2/2)/(t-s) := by field_simp; ring
  rw [f,sq_abs]
  apply (div_le_div_of_nonneg_right (add_le_add (p.trans m) (le_refl ((z-x)^2/2))) sp.le).trans
  have d0 := (abs_nonneg (x-y)).trans diam
  exact div_le_div_of_nonneg_left (by positivity) tp ts
end KS.Stability