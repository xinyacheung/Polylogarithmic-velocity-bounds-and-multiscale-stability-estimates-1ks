import KS.Stability.Reverse.JointPureTestRegularity
import KS.Stability.PhysicalSpace.ActualReceivingPureFlankReference
import KS.Stability.PhysicalSpace.TwoFlankJointTimeFields
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Integrability of the actual weak model uses just two square-integrable
spatial derivatives on the same clamped interval. -/
theorem reverse_joint_pure_flux_integrable (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (r : ℝ) (hr : 0<r) {K : ℝ} (hK : 0<K) (r₀ r₁ : ℝ)
    {t : ℝ} (ht : 0<t) (l u : ℝ) (hlu : l≤u) (F : ℝ → ℝ) (hF₁ : ContDiff ℝ 1 F)
    (hd : IntervalIntegrable (deriv (deriv F)) volume l u)
    (hd₂ : IntervalIntegrable (fun x => (deriv (deriv F) x)^2) volume l u) :
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let U := physicalKSHeightSlope φ hφ t
    let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let G := fun x => -(deriv (deriv F) x)*(w x*deriv (deriv F) x+
      2*deriv w x*deriv F x+deriv (deriv w) x*F x)+
      deriv F x*(w x*deriv F x+deriv w x*F x)-U x*w x*F x*deriv F x+
      wt x*(F x)^2/2
    IntervalIntegrable G volume l u := by
  intro w U wt G
  let D := deriv (deriv F)
  have hw : ContDiff ℝ 2 w := (physicalTwoFlankWeight_space_contDiff φ hφ r hr hK r₀ r₁ ht).of_le
    (show (2 : ℕ∞ω)≤3 by norm_num)
  have hw₁ : ContDiff ℝ 1 (deriv w) := (show ContDiff ℝ ((1 : ℕ∞ω)+1) w from hw).deriv'
  have hcW := hw.continuous.continuousOn (s := uIcc l u)
  have hcD := hw₁.continuous.continuousOn (s := uIcc l u)
  have hcDD := ((contDiff_one_iff_deriv.mp hw₁).2).continuousOn (s := uIcc l u)
  have hcF := hF₁.continuous.continuousOn (s := uIcc l u)
  have hcF₁ := ((contDiff_one_iff_deriv.mp hF₁).2).continuousOn (s := uIcc l u)
  have hU := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous.continuousOn
    (s := uIcc l u)
  have hwt : ContinuousOn wt (uIcc l u) := by
    rw [uIcc_of_le hlu]
    have H := (physicalTwoFlankWeight_joint_time_field φ hφ r hr hK r₀ r₁ ht
      (le_refl t) hlu).2
    have hMap : MapsTo (fun x : ℝ => (t,x)) (Icc l u) (Icc t t ×ˢ Icc l u) :=
      fun x hx => ⟨⟨le_rfl,le_rfl⟩,hx⟩
    change ContinuousOn ((fun z : ℝ × ℝ =>
      deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s z.2) z.1) ∘
        (fun x : ℝ => (t,x))) (Icc l u)
    exact H.comp (continuous_const.prodMk continuous_id).continuousOn hMap
  have H := ((((hd₂.continuousOn_mul hcW).neg.sub
    (hd.mul_continuousOn ((((continuousOn_const (c := (2 : ℝ))).mul hcD).mul hcF₁).add (hcDD.mul hcF)))).add
      ((hcF₁.mul ((hcW.mul hcF₁).add (hcD.mul hcF))).intervalIntegrable)).sub
        ((((hU.mul hcW).mul hcF).mul hcF₁).intervalIntegrable)).add
          (((hwt.mul (hcF.pow 2)).div_const 2).intervalIntegrable)
  apply H.congr_uIoo

  intro x _
  dsimp only [D,G,U,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply]
  ring


end KS.Stability