import KS.Stability.Estimates.RoughCompensationWeak
import KS.Foundations.H1Characterization
import KS.Foundations.SchwartzTesting

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped ENNReal Topology
namespace KS.Stability

/-- Pairing either real coordinate of a Schwartz test with a real
representative of a complex L² class. -/
private theorem real_test_pair (L : ℂ →L[ℝ] ℝ) (ψ : Schwartz) (a : L2)
    (u : ℝ → ℝ) (hu : (a : ℝ → ℂ) =ᵐ[volume] fun x => (u x : ℂ)) :
    Integrable (fun x => u x*L (ψ x)) ∧
    (∫ x, u x*L (ψ x)) = L (∫ x, ψ x*a x) := by
  have hi := integrable_schwartz_mul_L2 ψ a
  have he : (fun x => L (ψ x*a x)) =ᵐ[volume] fun x => u x*L (ψ x) := by
    filter_upwards [hu] with x hx
    rw [hx,mul_comm,← Complex.real_smul,map_smul,smul_eq_mul]
  exact ⟨(L.integrable_comp hi).congr he,(integral_congr_ae he.symm).trans (L.integral_comp_comm hi)⟩

theorem rough_compensation_distribution (d : ℝ) (hd : 0 ≤ d) (z : ℝ → ℝ)
    (hz : MemLp z 2 volume) (a b : L2)
    (ha : (a : ℝ → ℂ) =ᵐ[volume] fun x => (translatedCompensatedPrimitive d z x : ℂ))
    (hb : (b : ℝ → ℂ) =ᵐ[volume] fun x => ((z x-z (x-d) : ℝ) : ℂ)) :
    ∂_{(1 : ℝ)} (a : 𝓢'(ℝ, ℂ)) = (b : 𝓢'(ℝ, ℂ)) := by
  ext ψ
  rw [distribution_lineDerivOne_apply,Lp.toTemperedDistribution_apply,Lp.toTemperedDistribution_apply]
  simp only [smul_eq_mul]
  let D := SchwartzMap.derivCLM ℂ ℂ ψ
  have H (L : ℂ →L[ℝ] ℝ) : L (-(∫ x, D x*a x)) = L (∫ x, ψ x*b x) := by
    have H₁ := real_test_pair L D a _ ha
    have H₂ := real_test_pair L ψ b _ hb
    let ψR := fun x => L (ψ x)
    have hD (x : ℝ) : deriv ψR x = L (D x) := by
      exact (L.hasFDerivAt.comp_hasDerivAt x (ψ.differentiableAt (x := x)).hasDerivAt).deriv
    have Hψ : ContDiff ℝ 1 ψR := L.contDiff.comp (ψ.smooth 1)
    have ht : Tendsto ψR (cocompact ℝ) (𝓝 0) := by
      simpa only [map_zero,Function.comp_def,ψR] using ((L.continuous.tendsto 0).comp ψ.tendsto_cocompact)
    have hi : Integrable (fun x => translatedCompensatedPrimitive d z x*deriv ψR x) := by
      simpa only [hD] using H₁.1
    have h := rough_compensation_weak d hd z hz ψR Hψ ht hi H₂.1
    simp only [hD,ψR] at h
    rw [map_neg,← H₁.2,← H₂.2]
    linarith only [h]
  exact Complex.ext (H Complex.reCLM) (H Complex.imCLM)

end KS.Stability