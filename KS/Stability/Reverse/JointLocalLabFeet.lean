import KS.Stability.Reverse.JointLocalPhysicalIsolatedGrid
open Set SchwartzMap
namespace KS.Stability

/-- Shift the receiving band and both finite foot endpoints by precisely
the same physical drift. The two action minimizations differ by one
spatially constant height gauge, even at a boundary minimizer. -/
theorem reverse_joint_local_lab_feet (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch t a b h A B K : ℝ) :
    let H := physicalKSGalileanHeight φ hφ p epoch t
    let shift := p*(t-epoch)
    let G := fun x => physicalKSHeight φ hφ t x-p*x
    (∀ x∈Icc A B,∀ y∈Icc A B,∀ v∈Icc a b,∀ w∈Icc a b,
      (∀ z∈Icc a b,shallowForesightAction H h x v≤shallowForesightAction H h x z) →
      (∀ z∈Icc a b,shallowForesightAction H h y w≤shallowForesightAction H h y z) →
      |(x-v)/h-(y-w)/h|≤K) →
    ∀ x∈Icc (A+shift) (B+shift),∀ y∈Icc (A+shift) (B+shift),
      ∀ v∈Icc (a+shift) (b+shift),∀ w∈Icc (a+shift) (b+shift),
      (∀ z∈Icc (a+shift) (b+shift),shallowForesightAction G h x v≤shallowForesightAction G h x z) →
      (∀ z∈Icc (a+shift) (b+shift),shallowForesightAction G h y w≤shallowForesightAction G h y z) →
      |(x-v)/h-(y-w)/h|≤K := by
  intro H shift G spread x hx y hy v hv w hw vm wm
  have inside {A B z : ℝ} (hz : z∈Icc (A+shift) (B+shift)) : z-shift∈Icc A B := by
    constructor <;> linarith only [hz.1,hz.2]
  have eq (X f : ℝ) : shallowForesightAction G h (X+shift) (f+shift)=
      shallowForesightAction H h X f-p^2*(t-epoch)/2 := by
    unfold shallowForesightAction; dsimp only [G,H,physicalKSGalileanHeight]
    rw [add_sub_add_right_eq_sub]; dsimp only [shift]; ring
  have foot (x f : ℝ) (fm : ∀ z∈Icc (a+shift) (b+shift),
      shallowForesightAction G h x f≤shallowForesightAction G h x z) (z : ℝ) (hz : z∈Icc a b) :
      shallowForesightAction H h (x-shift) (f-shift)≤shallowForesightAction H h (x-shift) z := by
    have e := eq (x-shift) (f-shift)
    have g := eq (x-shift) z
    simp only [sub_add_cancel] at e g
    linarith only [e,g,fm (z+shift) ⟨by linarith only [hz.1],by linarith only [hz.2]⟩]
  simpa only [sub_sub_sub_cancel_right] using
    spread _ (inside hx) _ (inside hy) _ (inside hv) _ (inside hw) (foot x v vm) (foot y w wm)

end KS.Stability

