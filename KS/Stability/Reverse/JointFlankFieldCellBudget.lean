import KS.Stability.PhysicalSpace.FlankActualCellBudget
import KS.Stability.Reverse.JointFlankUniformErrors

open Set MeasureTheory

namespace KS.Stability

theorem reverse_joint_flank_field_error_bounds {r₀ r₁ C_U : ℝ}
    (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁) (hU₀ : 0 ≤ C_U) (d : ℝ) (hd : 0 < d) :
    ∃ m₀ C₂ C₀ : ℝ, 1 ≤ m₀ ∧ 0 ≤ C₂ ∧ 0 ≤ C₀ ∧
      ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (M c : ℝ) (hM₀ : 1 ≤ M) (_ : m₀ ≤ M) (_ : 0 ≤ c) {t : ℝ} (_ : 0 < t) (x speed : ℝ),
      let r := M^(-1/3+d)
      let hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM₀) _
      let C := physicalFlankReferenceCoefficients φ hφ r hr (M^(1-c)) r₀ r₁ t
      |C.velocity x-speed| ≤ M →
      (∀ y, r⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |C.velocity y-speed| ≤ M) →
      (∀ y, (-r)⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |C.velocity y-speed| ≤ M) →
      (∀ n, 1 ≤ n → n ≤ 4 → |iteratedDeriv n C.velocity x| ≤ C_U*M^(1+(n : ℝ)/3)) →
      |C.spatialError x| ≤ C₂*M^(2/3+2*c-d) ∧ |C.pressureError x| ≤ C₀*M^(4/3+4*c-d) := by
  obtain ⟨m₀,C₂,C₀,hm₀,hC₂,hC₀,hB⟩ :=
    reverse_joint_flank_uniform_reference_errors h₀ h₁ hU₀ d hd
  refine ⟨m₀,C₂,C₀,hm₀,hC₂,hC₀,fun φ hφ M c hM₀ hM hc t ht x speed hcen hl hr' hu => ?_⟩
  exact hB φ hφ M c hM₀ hM hc ht x speed hcen hl hr' hu



/-- Apply the exact W2 residual to an actual physical clamped-cell
test with no separate integrability assumption on the residual. -/
theorem reverse_joint_flank_field_cell_budget {r₀ r₁ C_U : ℝ}
    (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁) (hU₀ : 0 ≤ C_U) (d η : ℝ)
    (hd : 0 < d) (hη : 0 < η) :
    ∃ m₀ B : ℝ, 1 ≤ m₀ ∧ 0 ≤ B ∧
      ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (M c : ℝ) (hM₀ : 1 ≤ M) (_ : m₀ ≤ M) (_ : 0 ≤ c)
        {t : ℝ} (_ : 0 < t) (l u speed : ℝ) (_ : l ≤ u),
      let r := M^(-1/3+d)
      let hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM₀) _
      let C := physicalFlankReferenceCoefficients φ hφ r hr (M^(1-c)) r₀ r₁ t
      (∀ x ∈ Icc l u, |C.velocity x-speed| ≤ M) →
      (∀ x ∈ Icc l u, ∀ y, r⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |C.velocity y-speed| ≤ M) →
      (∀ x ∈ Icc l u, ∀ y, (-r)⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |C.velocity y-speed| ≤ M) →
      (∀ x ∈ Icc l u, ∀ n, 1 ≤ n → n ≤ 4 → |iteratedDeriv n C.velocity x| ≤ C_U*M^(1+(n : ℝ)/3)) →
      ∀ (P : ℝ → ℝ), Differentiable ℝ P → AbsolutelyContinuousOnInterval P l u →
        AbsolutelyContinuousOnInterval (deriv P) l u → P l = 0 → P u = 0 →
        IntervalIntegrable (fun x => (deriv (deriv P) x)^2) volume l u →
        IntervalIntegrable (fun x => P x*deriv (deriv P) x) volume l u →
        let D := fun x => 2*C.spatialError x*(deriv P x)^2-C.pressureError x*(P x)^2/2
        IntervalIntegrable D volume l u ∧
          (∫ x in l..u, D x) ≤ η*(∫ x in l..u, (deriv (deriv P) x)^2)+
            B*M^(4/3+4*c-d)*(∫ x in l..u, (P x)^2) := by
  obtain ⟨m₀,C₂,C₀,hm₀,hC₂,hC₀,hB⟩ :=
    reverse_joint_flank_field_error_bounds h₀ h₁ hU₀ d hd
  refine ⟨m₀,C₂^2/η+C₀/2,hm₀,by positivity,?_⟩
  intro φ hφ M c hM₀ hM hc t ht l u speed hlu
  dsimp only
  intro hcen hl hr' hu P hP hPac hDac hP_l hP_u hQ hMix
  let r := M^(-1/3+d)
  let hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM₀) _
  let K := M^(1-c)
  have hK : 0 < K := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM₀) _
  let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
  obtain ⟨he₂,he₀⟩ := physicalFlankReferenceCoefficients_continuousOn φ hφ r hr hK r₀ r₁ ht hlu
  have hp : ContinuousOn P (Icc l u) := hP.continuous.continuousOn
  have hdP : ContinuousOn (deriv P) (Icc l u) := by
    simpa only [uIcc_of_le hlu] using hDac.continuousOn
  have hErr : IntervalIntegrable (fun x => 2*C.spatialError x*(deriv P x)^2-
      C.pressureError x*(P x)^2/2) volume l u :=
    (((continuousOn_const.mul he₂).mul (hdP.pow 2)).sub
        ((he₀.mul (hp.pow 2)).div_const 2)).intervalIntegrable_of_Icc hlu
  have hbound (x : ℝ) (hx : x ∈ Ioc l u) :=
    let hy : x ∈ Icc l u := ⟨hx.1.le,hx.2⟩
    hB φ hφ M c hM₀ hM hc ht x speed (hcen x hy) (hl x hy) (hr' x hy) (hu x hy)
  refine ⟨hErr,?_⟩
  exact reference_cell_residual_physical_rate P C.spatialError C.pressureError hlu hP hPac hDac hP_l hP_u
    ((hp.pow 2).intervalIntegrable_of_Icc hlu) ((hdP.pow 2).intervalIntegrable_of_Icc hlu)
    hQ hMix hErr M c d C₂ C₀ η hM₀ hd.le hη hC₂
    (Filter.Eventually.of_forall fun x hx => (hbound x hx).1)
    (Filter.Eventually.of_forall fun x hx => (hbound x hx).2)



end KS.Stability


