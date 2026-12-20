import KS.Stability.FiniteIntervals.HLPhysicalGauge
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- Parent epoch change is a time-independent spatial shift and a constant
height gauge; a slope difference therefore has no extra error. -/
theorem finite_HL_parent_epoch_data (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch s : ℝ) :
    let k := p*(s-epoch)
    let H := physicalKSGalileanHeight φ hφ p epoch
    let Hs := physicalKSGalileanHeight φ hφ p s
    (∀ t y,physicalKSGalileanVelocity φ hφ p s t (y+k)=physicalKSGalileanVelocity φ hφ p epoch t y) ∧
    ∀ t y z,Hs t (y+k)-Hs t (z+k)=H t y-H t z := by
  intro k H Hs
  have move (t y : ℝ) : y+k+p*(t-s)=y+p*(t-epoch) := by dsimp [k]; ring
  constructor
  · intro t y; unfold physicalKSGalileanVelocity; rw [move]
  · intro t y z; unfold H Hs physicalKSGalileanHeight
    rw [move,move]; ring
/-- The receiving fixed spatial center in frame p+q must also be shifted
when its birth time differs from the original parent epoch. -/
theorem finite_HL_child_epoch_interval (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p q epoch s t l h : ℝ) :
    (∫ y in l+p*(s-epoch)..h+p*(s-epoch),(physicalKSGalileanVelocity φ hφ (p+q) s t y)^2)=
      ∫ y in l-q*(s-epoch)..h-q*(s-epoch),(physicalKSGalileanVelocity φ hφ (p+q) epoch t y)^2 := by
  let k := (p+q)*(s-epoch)
  have M := (finite_HL_parent_epoch_data φ hφ (p+q) epoch s).1
  let F := fun y => (physicalKSGalileanVelocity φ hφ (p+q) s t y)^2
  have shifted (y : ℝ) : F (y+k)=(physicalKSGalileanVelocity φ hφ (p+q) epoch t y)^2 := by dsimp [F,k]; rw [M]
  have Q := intervalIntegral.integral_comp_add_right F (a:=l-q*(s-epoch)) (b:=h-q*(s-epoch)) k
  rw [show l-q*(s-epoch)+k=l+p*(s-epoch) by dsimp [k]; ring,
    show h-q*(s-epoch)+k=h+p*(s-epoch) by dsimp [k]; ring] at Q
  simp only [shifted] at Q
  exact Q.symm
end KS.Stability
