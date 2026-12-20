import KS.Stability.Reverse.JointLogProfileJets
open Set Filter
open scoped NNReal ContDiff Topology BigOperators
namespace KS.Stability

/-- Two decaying normalized jets suffice to control both physical moment weights
at the same squared tail scale. The constants are independent of core size. -/
theorem reverse_joint_flank_moment_weights {r₀ r₁ : ℝ} (h₀ : 0≤r₀) (h₁ : r₀<r₁)
    (hPos : 0<1-3*r₁^4/20) {T : ℝ} (hT : 0≤T) :
    ∃ C : ℝ,0≤C ∧ ∀ (v : ℝ → ℝ),ContDiff ℝ 2 v →
      ∀ (x k η : ℝ),0≤k → 0≤η → η≤T →
      |deriv v x|≤k*η → |deriv (deriv v) x|≤k^2*η →
      let b := fun y => -(Real.log (flankReferenceProfile r₀ r₁ (v y)))/2
      let a := deriv b
      146*(a x)^4+36*(deriv a x)^2≤C*k^4*η^2 ∧ 72*(a x)^2≤C*k^2*η^2 := by
  let f := fun y => -(Real.log (flankReferenceProfile r₀ r₁ y))/2
  obtain ⟨cf,H⟩ := reverse_joint_log_profile_jets h₀ h₁ hPos
  obtain ⟨B,hB,b₁⟩ := H 1 (by decide)
  obtain ⟨D,hD,b₂⟩ := H 2 (by decide)
  let N := D*T+B
  have Np : 0≤N := add_nonneg (mul_nonneg hD hT) hB
  let C := (146*B^4*T^2+36*N^2)+72*B^2
  have cp : 0≤C := by dsimp only [C]; positivity
  refine ⟨C,cp,?_⟩
  intro v cv x k η hk he et dv dd b a
  have df : Differentiable ℝ f := cf.differentiable (by simp)
  have f₂ : ContDiff ℝ 2 f := cf.of_le (by simp)
  have e : a=fun y => deriv f (v y)*deriv v y := funext (fun y =>
    ((df (v y)).hasDerivAt.comp y ((cv.differentiable (by decide)) y).hasDerivAt).deriv)
  have eq₂ : deriv a x=deriv (deriv f) (v x)*deriv v x*deriv v x+deriv f (v x)*deriv (deriv v) x := by
    rw [e]
    exact (((f₂.differentiable_deriv_two (v x)).hasDerivAt.comp x ((cv.differentiable (by decide)) x).hasDerivAt).mul (cv.differentiable_deriv_two x).hasDerivAt).deriv
  have ds : |deriv f (v x)|≤B := by simpa only [iteratedDeriv_one] using b₁ (v x)
  have dds : |deriv (deriv f) (v x)|≤D := by simpa only [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using b₂ (v x)
  have aa : |a x|≤B*(k*η) := by
    rw [e,abs_mul]
    exact mul_le_mul ds dv (abs_nonneg _) hB
  have aa' : |deriv a x|≤N*(k^2*η) := by
    rw [eq₂]
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    have Q := mul_le_mul (mul_le_mul dds dv (abs_nonneg _) hD) dv (abs_nonneg _) (mul_nonneg hD (mul_nonneg hk he))
    have R := mul_le_mul ds dd (abs_nonneg _) hB
    have X := mul_le_mul_of_nonneg_left et (show 0≤D*k^2*η by positivity)
    dsimp only [N]
    nlinarith only [Q,R,X]
  have aa₂ := pow_le_pow_left₀ (abs_nonneg _) aa 2
  have aa₄ := pow_le_pow_left₀ (abs_nonneg _) aa 4
  have ad₂ := pow_le_pow_left₀ (abs_nonneg _) aa' 2
  rw [sq_abs] at aa₂ ad₂
  have ab₄ : |a x|^4=(a x)^4 := calc
    _ = (|a x|^2)^2 := by ring
    _ = _ := by rw [sq_abs]; ring
  rw [ab₄] at aa₄
  have et₂ := pow_le_pow_left₀ he et 2
  have mx := mul_le_mul_of_nonneg_left et₂ (show 0≤B^4*k^4*η^2 by positivity)
  dsimp only [C]
  constructor
  · nlinarith only [aa₄,ad₂,mx,show 0≤72*B^2*k^4*η^2 by positivity]
  · nlinarith only [aa₂,show 0≤(146*B^4*T^2+36*N^2)*k^2*η^2 by positivity]
end KS.Stability
