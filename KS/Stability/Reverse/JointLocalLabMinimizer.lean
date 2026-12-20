import KS.Stability.Reverse.JointLocalLabFeet
open Set SchwartzMap
namespace KS.Stability

/-- Every actual finite Galilean minimizing label becomes an actual
minimizer for the lab finite height at the same epoch. -/
theorem reverse_joint_local_lab_minimizer (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch t a b h X f : ℝ) (hf : f∈Icc a b) :
    let H := physicalKSGalileanHeight φ hφ p epoch t
    let shift := p*(t-epoch)
    let G := fun x => physicalKSHeight φ hφ t x-p*x
    (∀ y∈Icc a b,shallowForesightAction H h X f≤shallowForesightAction H h X y) →
    f+shift∈Icc (a+shift) (b+shift) ∧ ∀ y∈Icc (a+shift) (b+shift),
      shallowForesightAction G h (X+shift) (f+shift)≤shallowForesightAction G h (X+shift) y := by
  intro H shift G best
  have eq (u : ℝ) : shallowForesightAction G h (X+shift) (u+shift)=
      shallowForesightAction H h X u-p^2*(t-epoch)/2 := by
    unfold shallowForesightAction
    dsimp only [G,H,physicalKSGalileanHeight]; rw [add_sub_add_right_eq_sub]; dsimp only [shift]; ring
  refine ⟨⟨by linarith only [hf.1],by linarith only [hf.2]⟩,?_⟩
  intro y hy
  have g := eq (y-shift)
  rw [sub_add_cancel] at g
  rw [eq f,g]
  exact sub_le_sub_right (best _ ⟨by linarith only [hy.1],by linarith only [hy.2]⟩) _

end KS.Stability
