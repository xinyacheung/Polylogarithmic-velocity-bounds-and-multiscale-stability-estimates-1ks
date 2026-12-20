import KS.Stability.PhysicalSpace.LinearizedHeightSecondJetTransfer
import KS.Stability.Estimates.CompactL2Translation

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal

namespace KS.Stability

/-- All three actual spatial jets converge uniformly in the square
integral on every closed positive elapsed tail. The second weak
derivative is the same H² slope lift used in the physical equation. -/
theorem IsPhysicalLinearizedHeight.three_regularized_jets_small
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T δ : ℝ≥0)
    (hδ : 0 < δ) (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) :
    let I := Icc (δ : ℝ) (T : ℝ)
    ∃ (Z : C(I,H2)) (F : Fin 3 → C(I,L2)),
      (∀ t, h2ToL2 (Z t) = h1D1 (P (includeTimeIntervalFrom δ T t))) ∧
      (∀ t, F 2 t = h2D1 (Z t)) ∧
      (∀ t, F 0 t = h1ToL2 (P (includeTimeIntervalFrom δ T t))) ∧
      (∀ t, F 1 t = h1D1 (P (includeTimeIntervalFrom δ T t))) ∧
      (∀ t, (F 2 t : 𝓢'(ℝ, ℂ)) =
        ∂_{(1 : ℝ)} (F 1 t : 𝓢'(ℝ, ℂ))) ∧
      ∀ η : ℝ, 0 < η → ∃ r > 0, ∀ (ρ : Schwartz) (ε : ℝ), ε < r → HasCompactSupport (ρ : ℝ → ℂ) →
        (∀ x, 0 ≤ (ρ x).re) → (∀ x, (ρ x).im = 0) → (∫ x, (ρ x).re) = 1 →
        (∀ x, ε < |x| → (ρ x).re = 0) → ∀ (t : I) (j : Fin 3),
        let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
          (centeredLinearizedHeightKernel ρ) ((s : ℝ)+(t : ℝ))
        let J := fun x => iteratedDeriv (j : ℕ) V x - (F j t x).re
        Integrable (fun x => (J x)^2) volume ∧ (∫ x, (J x)^2) ≤ η^2 := by
  dsimp only
  let I := Icc (δ : ℝ) (T : ℝ)
  let _ : CompactSpace I := compactSpace_Icc (δ : ℝ) (T : ℝ)
  obtain ⟨Z,hZ⟩ := hP.exists_H2_tail φ₀ hφ s T δ hδ P₀ P
  let G := fun t => P (includeTimeIntervalFrom δ T t)
  have hG : Continuous G := P.continuous.comp (includeTimeIntervalFrom δ T).continuous
  let F₀ : C(I,L2) := ⟨fun t => h1ToL2 (G t),h1ToL2.continuous.comp hG⟩
  let F₁ : C(I,L2) := ⟨fun t => h1D1 (G t),h1D1.continuous.comp hG⟩
  let F₂ : C(I,L2) := ⟨fun t => h2D1 (Z t),h2D1.continuous.comp Z.continuous⟩
  let F : Fin 3 → C(I,L2) := ![F₀,F₁,F₂]
  refine ⟨Z,F,hZ,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro t
    change (h2D1 (Z t) : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (h1D1 (G t) : 𝓢'(ℝ, ℂ))
    rw [h2D1_toDistribution, hZ t]
  · intro η hη
    obtain ⟨r₀,hr₀,h₀⟩ := compact_centered_tests F₀ hη
    obtain ⟨r₁,hr₁,h₁⟩ := compact_centered_tests F₁ hη
    obtain ⟨r₂,hr₂,h₂⟩ := compact_centered_tests F₂ hη
    let r := min r₀ (min r₁ r₂)
    have hr : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
    refine ⟨r,hr,?_⟩
    intro ρ ε hε hc hp hi hm hs t j
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel ρ) ((s : ℝ)+(t : ℝ))
    have hr₀' : ε < r₀ := hε.trans_le (min_le_left _ _)
    have hr₁' : ε < r₁ := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hr₂' : ε < r₂ := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    fin_cases j
    · have he (x : ℝ) : iteratedDeriv 0 V x =
          (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) (F₀ t)).re :=
        hP.regularizedValue_at φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
          (includeTimeIntervalFrom δ T t) x
      change Integrable (fun x => (iteratedDeriv 0 V x - (F₀ t x).re)^2) volume ∧
        (∫ x, (iteratedDeriv 0 V x - (F₀ t x).re)^2) ≤ η^2
      simpa only [he] using h₀ ρ ε hr₀' hp hi hm hs t
    · have he (x : ℝ) : iteratedDeriv 1 V x =
          (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) (F₁ t)).re := by
        rw [iteratedDeriv_one]
        change deriv (fun y => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
          (centeredLinearizedHeightKernel ρ) ((s : ℝ) + (includeTimeIntervalFrom δ T t : ℝ)) y) x =
          (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) (h1D1 (P (includeTimeIntervalFrom δ T t)))).re
        exact deriv_regularizedHeight_eq_test_slope φ₀ hφ s T P₀ P hP ρ hc (includeTimeIntervalFrom δ T t) x
      change Integrable (fun x => (iteratedDeriv 1 V x - (F₁ t x).re)^2) volume ∧
        (∫ x, (iteratedDeriv 1 V x - (F₁ t x).re)^2) ≤ η^2
      simpa only [he] using h₁ ρ ε hr₁' hp hi hm hs t
    · have he (x : ℝ) : iteratedDeriv 2 V x =
          (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) (F₂ t)).re :=
        hP.second_regularized_jet_eq_test φ₀ hφ s T P₀ P ρ hc
          (includeTimeIntervalFrom δ T t) (Z t) (hZ t) x
      change Integrable (fun x => (iteratedDeriv 2 V x - (F₂ t x).re)^2) volume ∧
        (∫ x, (iteratedDeriv 2 V x - (F₂ t x).re)^2) ≤ η^2
      simpa only [he] using h₂ ρ ε hr₂' hp hi hm hs t


end KS.Stability
