import KS.Stability.Localization.LateBoxMasses
import KS.Stability.Localization.TerminalTrueBox
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Fixed physical subscale, prior to passing to a limit. The terminal
mass bound is proportional to the spatial radius for a bounded comparison
profile and a small true spacetime L⁴ error on the rescaled subbox. -/
theorem local_terminal_subscale :
    ∃ C : ℝ, 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch x₀ r L c l M : ℝ), 0<l → 1≤l*L → 0≤M →
      (∀ s∈Icc (-1:ℝ) 0,0<epoch+r^4*((l*L)*s)) →
      (r^2/(l*L))^2≤4*((l*L)^3)⁻¹ →
      let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
      let F := fun z : ℝ × ℝ => U (l*z.1) (c+l*z.2)
      let μ := (volume.restrict (Ioc (-1:ℝ) 0)).prod (volume.restrict (Ioc (-1:ℝ) 1))
      ∀ w : ℝ × ℝ → ℝ,(∀ᵐ z ∂μ,|w z|≤M) → Integrable (fun z => |F z-w z|^4) μ →
      (∫ z,|F z-w z|^4 ∂μ)≤1 →
      (∫ x in c-l/2..c+l/2,(U 0 x)^2)≤C*(1+M^4)*l := by
  obtain ⟨K,hK,rule⟩ := local_terminal_true_box
  refine ⟨64*K,by linarith,?_⟩
  intro φ hφ p epoch x₀ r L c l M hl hL hM time fee U F μ w hw err small
  let V := finiteProtectedHLSlowVelocity φ hφ p epoch (x₀+r*(L*c)) r (l*L)
  have changeFrame (s y : ℝ) : V s y=U (l*s) (c+l*y) := by
    change r^3*physicalKSGalileanVelocity φ hφ p epoch (epoch+r^4*((l*L)*s)) ((x₀+r*(L*c))+r*((l*L)*y))=
      r^3*physicalKSGalileanVelocity φ hφ p epoch (epoch+r^4*(L*(l*s))) (x₀+r*(L*(c+l*y)))
    rw [show (l*L)*s=L*(l*s) by ring,show (x₀+r*(L*c))+r*((l*L)*y)=x₀+r*(L*(c+l*y)) by ring]
  have cont := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀+r*(L*c)) (l:=(-1:ℝ)) (h:=1) time 0 (by decide)
  simp only [iteratedDeriv_zero] at cont
  have cf : ContinuousOn F (Icc (-1:ℝ) 0 ×ˢ Icc (-1:ℝ) 1) :=
    cont.congr (fun z _ => (changeFrame z.1 z.2).symm)
  have mass := local_late_box_masses F w M cf hM hw err small
  have R := rule φ hφ p epoch (x₀+r*(L*c)) r (l*L) (-1) 0 hL (by norm_num) time fee
  change (∫ y in (-(1/2):ℝ)..1/2,(V 0 y)^2)≤K*((∫ s in (-1:ℝ)..0,∫ y in (-1:ℝ)..1,(V s y)^2)+
    (∫ s in (-1:ℝ)..0,∫ y in (-1:ℝ)..1,|V s y|^3)) at R
  simp only [changeFrame,mul_zero] at R
  have P := R.trans (mul_le_mul_of_nonneg_left mass (zero_le_one.trans hK))
  have jac := intervalIntegral.integral_comp_add_mul (fun x => (U 0 x)^2) (a:=(-(1/2):ℝ)) (b:=1/2) hl.ne' c
  simp only [smul_eq_mul] at jac
  rw [show c+l* -(1/2)=c-l/2 by ring,show c+l*(1/2)=c+l/2 by ring] at jac
  rw [jac] at P
  have T := mul_le_mul_of_nonneg_left P hl.le
  rwa [←mul_assoc,mul_inv_cancel₀ hl.ne',one_mul,show l*(K*(64*(1+M^4)))=64*K*(1+M^4)*l by ring] at T
end KS.Stability
