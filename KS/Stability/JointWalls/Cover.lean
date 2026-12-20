import KS.Stability.Clamped.PiecewiseWallFlow
open Set
namespace KS.Stability
/-- Restrict either cover to an arbitrary closed subinterval of its domain. -/
theorem WallCover.onInterval {L R : ℝ → ℝ} {a b : ℝ} (C : WallCover L R a b)
    {x y : ℝ} (ax : a≤x) (xy : x≤y) (yb : y≤b) : WallCover L R x y := by
  induction C generalizing x y with
  | leaf hab p v q e hl hr =>
    exact .leaf xy p v q e (fun t ht => hl t ⟨ax.trans ht.1,ht.2.trans yb⟩)
      (fun t ht => hr t ⟨ax.trans ht.1,ht.2.trans yb⟩)
  | join A B ihA ihB =>
    rename_i a b c
    by_cases h : y≤c
    · exact ihA ax xy h
    by_cases j : c≤x
    · exact ihB j xy yb
    exact .join (ihA ax (le_of_not_ge j) le_rfl) (ihB le_rfl (le_of_not_ge h) yb)

/-- Each of the two left and two right physical walls has an affine formula
on the same closed leaves, even when the covers' cuts differ. -/
inductive JointWallCover (lc rc lm rm : ℝ → ℝ) : ℝ → ℝ → Prop
  | leaf {a b} (ab : a≤b) (p v q e P V Q E : ℝ)
    (hl : ∀ t∈Icc a b,lc t=p+v*t) (hr : ∀ t∈Icc a b,rc t=q+e*t)
    (hL : ∀ t∈Icc a b,lm t=P+V*t) (hR : ∀ t∈Icc a b,rm t=Q+E*t) :
    JointWallCover lc rc lm rm a b
  | join {a b c} : JointWallCover lc rc lm rm a c →
    JointWallCover lc rc lm rm c b → JointWallCover lc rc lm rm a b

theorem joint_wall_cover {lc rc lm rm : ℝ → ℝ} {a b : ℝ}
    (A : WallCover lc rc a b) (B : WallCover lm rm a b) :
    JointWallCover lc rc lm rm a b := by
  induction A with
  | leaf hab p v q e hl hr =>
    induction B with
    | leaf _ P V Q E hL hR => exact .leaf hab p v q e P V Q E hl hr hL hR
    | join U V ihU ihV =>
      apply JointWallCover.join
      · exact ihU U.ordered (fun t ht => hl t ⟨ht.1,ht.2.trans V.ordered⟩)
          (fun t ht => hr t ⟨ht.1,ht.2.trans V.ordered⟩)
      · exact ihV V.ordered (fun t ht => hl t ⟨U.ordered.trans ht.1,ht.2⟩)
          (fun t ht => hr t ⟨U.ordered.trans ht.1,ht.2⟩)
  | join U V ihU ihV =>
    exact .join (ihU (B.onInterval le_rfl U.ordered V.ordered))
      (ihV (B.onInterval U.ordered V.ordered le_rfl))
end KS.Stability