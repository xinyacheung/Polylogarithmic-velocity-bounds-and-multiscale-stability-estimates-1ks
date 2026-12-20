import KS.Stability.Reverse.JointLocalPhysicalLongShort
open Set SchwartzMap
namespace KS.Stability

/-- Finite minimum under a simultaneous shift of receiver and both ends,
with a spatially constant change of height gauge. -/
theorem reverse_joint_local_lab_value (H G : ℝ→ℝ) {a b h x M shift C : ℝ}
    (hp : 0<h) (mp : 0≤M) (hx : x∈Icc a b)
    (lip : ∀ y∈Icc a b,∀ z∈Icc a b, |H y-H z|≤M*|y-z|)
    (eq : ∀ y∈Icc a b,G (y+shift)=H y+C) :
    finiteProtectedHLValue G (a+shift) (b+shift) h (x+shift)=
      finiteProtectedHLValue H a b h x+C := by
  obtain ⟨f,hf,fm,fv,_⟩ := finiteProtectedHLValue_attained hp mp hx lip
  have act (y : ℝ) (hy : y∈Icc a b) :
      shallowForesightAction G h (x+shift) (y+shift)=shallowForesightAction H h x y+C := by
    unfold shallowForesightAction
    rw [add_sub_add_right_eq_sub,eq y hy]; ring
  have fb : f+shift∈Icc (a+shift) (b+shift) := ⟨by linarith only [hf.1],by linarith only [hf.2]⟩
  have gm (y : ℝ) (hy : y∈Icc (a+shift) (b+shift)) :
      shallowForesightAction G h (x+shift) (f+shift)≤shallowForesightAction G h (x+shift) y := by
    let z := y-shift
    have iz : z∈Icc a b := by dsimp only [z]; constructor <;> linarith only [hy.1,hy.2]
    have same := act z iz
    rw [show z+shift=y by dsimp only [z]; ring] at same
    rw [act f hf,same]
    exact add_le_add_left (fm z iz) _
  rw [finiteProtectedHLValue_eq_of_min fb gm,act f hf,fv]

/-- At the final time the old height has to be viewed with the same
terminal lab shift, even when the frame has moved since its birth. -/
theorem reverse_joint_local_lab_comparison (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch s T a b h x M E : ℝ) (hp : 0<h) (Tp : 0<T) (mp : 0≤M) (hx : x∈Icc a b) :
    let H := physicalKSGalileanHeight φ hφ p epoch
    let shift := p*(s+T-epoch)
    let C := -(p^2*(s+T-epoch)/2)
    let G := fun y => physicalKSHeight φ hφ (s+T) y-p*y
    let G₀ := fun y => H s (y-shift)+C
    (∀ y∈Icc a b,∀ z∈Icc a b, |H s y-H s z|≤M*|y-z|) →
    (∀ y∈Icc a b,∀ z∈Icc a b, |H (s+T) y-H (s+T) z|≤M*|y-z|) →
    |finiteProtectedHLValue (H (s+T)) a b h x-finiteProtectedHLValue (H s) a b (h+T) x|≤E →
    |finiteProtectedHLValue G (a+shift) (b+shift) h (x+shift)-
      finiteProtectedHLValue G₀ (a+shift) (b+shift) (h+T) (x+shift)|≤E := by
  intro H shift C G G₀ birth terminal close
  have fin (y : ℝ) (_ : y∈Icc a b) : G (y+shift)=H (s+T) y+C := by
    dsimp only [G,shift,H,C,physicalKSGalileanHeight]; ring
  have old (y : ℝ) (_ : y∈Icc a b) : G₀ (y+shift)=H s y+C := by dsimp only [G₀]; rw [add_sub_cancel_right]
  rw [reverse_joint_local_lab_value _ _ hp mp hx terminal fin,
    reverse_joint_local_lab_value _ _ (add_pos hp Tp) mp hx birth old,add_sub_add_right_eq_sub]
  exact close

end KS.Stability
