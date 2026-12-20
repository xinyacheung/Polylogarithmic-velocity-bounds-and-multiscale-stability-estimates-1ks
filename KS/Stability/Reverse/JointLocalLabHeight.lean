import KS.Stability.Reverse.JointLocalParentHeight
open Set SchwartzMap
namespace KS.Stability

/-- Transport the finite parent cap and height Lipschitz bound to the
terminal lab interval with the same physical time and the same centre. -/
theorem reverse_joint_local_lab_height (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch t z a b h M H : ℝ) (hp : 0≤h*M)
    (cap : ∀ x∈Icc a b,|physicalKSGalileanVelocity φ hφ p epoch t x|≤M)
    (lip : ∀ x∈Icc a b,∀ y∈Icc a b,
      |physicalKSGalileanHeight φ hφ p epoch t x-physicalKSGalileanHeight φ hφ p epoch t y|≤M*|x-y|)
    (room : Icc (z-H) (z+H)⊆Ioo (a+4*h*M) (b-4*h*M)) :
    let shift := p*(t-epoch)
    let Z := z+shift
    let G := fun x => physicalKSHeight φ hφ t x-p*x
    (∀ x,|x-Z|≤H → |physicalKSHeightSlope φ hφ t x-p|≤M) ∧
    (∀ x∈Icc (a+shift) (b+shift),∀ y∈Icc (a+shift) (b+shift),|G x-G y|≤M*|x-y|) ∧
    Icc (Z-H) (Z+H)⊆Ioo (a+shift+4*h*M) (b+shift-4*h*M) := by
  intro shift Z G
  have move {d f x : ℝ} (hx : x∈Icc (d+shift) (f+shift)) : x-shift∈Icc d f := by
    constructor <;> linarith only [hx.1,hx.2]
  have block {y : ℝ} (hy : y∈Icc (Z-H) (Z+H)) : y-shift∈Ioo (a+4*h*M) (b-4*h*M) := by
    apply room; dsimp only [Z] at hy; constructor <;> linarith only [hy.1,hy.2]
  have gauge (y : ℝ) : G y=physicalKSGalileanHeight φ hφ p epoch t (y-shift)-p^2*(t-epoch)/2 := by
    dsimp only [G,physicalKSGalileanHeight,shift]; rw [sub_add_cancel]; ring
  refine ⟨?_,?_,?_⟩
  · intro y hy
    have bi := block (show y∈Icc (Z-H) (Z+H) from ⟨by linarith only [(abs_le.mp hy).1],by linarith only [(abs_le.mp hy).2]⟩)
    have c := cap (y-shift) ⟨by nlinarith only [bi.1,hp],by nlinarith only [bi.2,hp]⟩
    simpa only [physicalKSGalileanVelocity,shift,sub_add_cancel] using c
  · intro y hy w hw; rw [gauge y,gauge w,sub_sub_sub_cancel_right]
    simpa only [sub_sub_sub_cancel_right] using lip _ (move hy) _ (move hw)
  · intro y hy; have bi := block hy; constructor <;> linarith only [bi.1,bi.2]

end KS.Stability
