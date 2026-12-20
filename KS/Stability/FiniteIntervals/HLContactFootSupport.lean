import KS.Stability.PhysicalSpace.GalileanFrame
import KS.Stability.FiniteIntervals.FrozenSupport
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Support of the true laboratory height at one fixed terminal foot. -/
def HLFootSupport (F : ℝ → ℝ) (X h w : ℝ) : Prop :=
  ∃ q : ℝ,∀ z, |z-X|≤w → F X+q*(z-X)-(z-X)^2/(2*h)≤F z

theorem finite_HL_foot_support_shrink {F : ℝ → ℝ} {X h w h' w' : ℝ}
    (old : HLFootSupport F X h w) (pos : 0<h') (age : h'≤h) (side : w'≤w) :
    HLFootSupport F X h' w' := by
  obtain ⟨q,supp⟩ := old
  refine ⟨q,?_⟩
  intro z hz
  have loss := div_le_div_of_nonneg_left (sq_nonneg (z-X)) (show 0<2*h' by positivity)
    (mul_le_mul_of_nonneg_left age (by norm_num : (0:ℝ)≤2))
  linarith only [supp z (hz.trans side),loss]

theorem finite_HL_foot_support_from_frame
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch t y l u h w : ℝ)
    (inner : y∈Icc (l+w) (u-w))
    (old : ∃ q : ℝ,∀ z∈Icc l u,physicalKSGalileanHeight φ hφ p epoch t y+
      q*(z-y)-(z-y)^2/(2*h)≤physicalKSGalileanHeight φ hφ p epoch t z) :
    HLFootSupport (physicalKSHeight φ hφ t) (y+p*(t-epoch)) h w := by
  obtain ⟨q,supp⟩ := old
  refine ⟨q+p,?_⟩
  intro z hz
  let z':=z-p*(t-epoch)
  have diff : z'-y=z-(y+p*(t-epoch)) := by dsimp only [z'];ring
  have frame : z'+p*(t-epoch)=z := sub_add_cancel ..
  obtain ⟨lo,hi⟩ := abs_le.mp hz
  have s := supp z' ⟨by linarith only [inner.1,lo,diff], by linarith only [inner.2,hi,diff]⟩
  simp only [physicalKSGalileanHeight,frame,diff] at s
  dsimp only [z'] at s
  linarith only [s]

theorem finite_HL_foot_support_centered
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p t X h w : ℝ) (hw : 0≤w)
    (old : HLFootSupport (physicalKSHeight φ hφ t) X h w) :
    let F:=physicalKSGalileanHeight φ hφ p t t
    F X≤twoFootEnvelopeIn F h (X-w) (X+w) X := by
  intro F
  obtain ⟨q,supp⟩ := old
  apply finiteTwoFoot_ge_lower_parabola (p:=q-p) ⟨by linarith only [hw],by linarith only [hw]⟩
  intro z hz
  have h := supp z (abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)
  simp only [F,physicalKSGalileanHeight,sub_self,mul_zero,add_zero,zero_div,sub_zero]
  linarith only [h]
end KS.Stability
