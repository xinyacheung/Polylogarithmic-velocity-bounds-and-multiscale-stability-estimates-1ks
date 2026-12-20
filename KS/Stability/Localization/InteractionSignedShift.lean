import KS.Stability.Localization.InteractionHyperbolicQuarter
open Set MeasureTheory
namespace KS.Stability
/-- Negative shifts on a true compact interval are positive shifts at
one displaced fixed center. All integrations keep the same time history. -/
theorem local_interaction_signed_shift (w : ℝ→ℝ→ℝ) {a b c B L M ξ : ℝ}
    (small : |ξ|≤L)
    (pos : ∀ z,|z-c|≤L → ∀ k : ℝ,0<k → k≤L →
      (∫ t in a..b,∫ x in z-B..z+B,(w t (x+k)-w t x)^4)≤M*Real.sqrt k) :
    (∫ t in a..b,∫ x in c-B..c+B,(w t (x+ξ)-w t x)^4)≤M*Real.sqrt |ξ| := by
  rcases lt_trichotomy ξ 0 with neg|rfl|xp
  · have eq (t : ℝ) : (∫ x in c-B..c+B,(w t (x+ξ)-w t x)^4)=
        ∫ x in (c+ξ)-B..(c+ξ)+B,(w t (x+(-ξ))-w t x)^4 := by
      let F := fun x => (w t (x+(-ξ))-w t x)^4
      have move := intervalIntegral.integral_comp_add_right F ξ (a:=c-B) (b:=c+B)
      have point (x : ℝ) : (w t (x+ξ)-w t x)^4=F (x+ξ) := by
        dsimp only [F]; rw [add_neg_cancel_right]; ring
      rw [show (c+ξ)-B=c-B+ξ by ring,show (c+ξ)+B=c+B+ξ by ring]
      simp only [point]; exact move
    simp only [eq,abs_of_neg neg] at *
    exact pos (c+ξ) (by rwa [add_sub_cancel_left,abs_of_neg neg]) (-ξ) (neg_pos.mpr neg) small
  · simp
  · rw [abs_of_pos xp] at small ⊢
    exact pos c (by simpa only [sub_self,abs_zero] using xp.le.trans small) ξ xp small
end KS.Stability