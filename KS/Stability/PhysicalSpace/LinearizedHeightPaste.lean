import KS.Stability.PhysicalSpace.LinearizedHeightStep
import KS.Stability.PhysicalSpace.LinearizedHeightExtension

open MeasureTheory SchwartzMap
open scoped NNReal

namespace KS.Stability

theorem linearizedHeightWeakRHS_at (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P : C(TimeInterval T, H1)) (ψ : Schwartz) (t : TimeInterval T) :
    linearizedHeightWeakRHS φ₀ hφ s T P ψ t =
      schwartzTestL2 (schwartzLinear 0 ψ) (h1ToL2 (P t)) -
        schwartzTestL1 ψ (productL1 (h1D1 (globalHeight φ₀ hφ (s + timeNNReal t))) (h1D1 (P t)) +
          productL1 (h1D1 (P t)) (h1D1 (globalHeight φ₀ hφ (s + timeNNReal t)))) := by
  let eval (r : TimeInterval T) :=
    schwartzTestL2 (schwartzLinear 0 ψ) (h1ToL2 (P r)) -
      schwartzTestL1 ψ (productL1 (shiftedKSHeightSlope φ₀ hφ s T r) (h1D1 (P r)) +
        productL1 (h1D1 (P r)) (shiftedKSHeightSlope φ₀ hφ s T r))
  exact congrArg eval (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property t.property)

/-- Two adjoining true weak solutions give the weak equation across the seam,
with the common trace cancelling exactly once. -/
theorem IsPhysicalLinearizedHeight.paste (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s a b : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval a, H1)) (Q : C(TimeInterval b, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s a P₀ P)
    (hQ : IsPhysicalLinearizedHeight φ₀ hφ (s + a) b (P (terminalTime a)) Q) :
    IsPhysicalLinearizedHeight φ₀ hφ s (a + b) P₀ (pasteLinearizedHeight a b P Q hQ.1) := by
  let G := pasteLinearizedHeight a b P Q hQ.1
  have ha0 : (0 : ℝ) ≤ a := a.property
  have hl (t : TimeInterval (a + b)) (ht : (t : ℝ) ≤ a) :
      G t = P ⟨t, t.property.1, ht⟩ :=
    pasteLinearizedHeight_left a b P Q hQ.1 t ht
  have hr (t : TimeInterval (a + b)) (ht : (a : ℝ) ≤ t) :
      G t = Q (tailTime t ht) :=
    pasteLinearizedHeight_right a b P Q hQ.1 t ht
  refine ⟨(hl (initialTime _) ha0).trans hP.1, ?_, ?_⟩
  · intro t
    by_cases ht : (t : ℝ) ≤ a
    · rw [hl t ht]; exact hP.2.1 _
    · rw [hr t (le_of_not_ge ht)]; exact hQ.2.1 _
  · intro ψ t
    let F := linearizedHeightWeakRHS φ₀ hφ s (a + b) G ψ
    let F₁ := linearizedHeightWeakRHS φ₀ hφ s a P ψ
    let F₂ := linearizedHeightWeakRHS φ₀ hφ (s + a) b Q ψ
    change _ = ∫ r : ℝ in 0..(t : ℝ), F r
    have hL (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ (a : ℝ)) : F r = F₁ r := by
      let v : TimeInterval (a + b) := ⟨r, hr₀, hr₁.trans
        (le_add_of_nonneg_right b.property)⟩
      change linearizedHeightWeakRHS φ₀ hφ s (a + b) G ψ v =
        linearizedHeightWeakRHS φ₀ hφ s a P ψ (⟨r, hr₀, hr₁⟩ : TimeInterval a)
      rw [linearizedHeightWeakRHS_at, linearizedHeightWeakRHS_at, hl v hr₁]
      rfl
    by_cases hta : (t : ℝ) ≤ a
    · rw [hl t hta, hP.2.2 ψ ⟨t, t.property.1, hta⟩]
      exact intervalIntegral.integral_congr_Ioo_of_le t.property.1
        (fun r hr => (hL r hr.1.le (hr.2.le.trans hta)).symm)
    · have hat : (a : ℝ) ≤ t := le_of_not_ge hta
      let τ := tailTime t hat
      have hR (r : ℝ) (hra : (a : ℝ) ≤ r) (hrt : r ≤ t) : F r = F₂ (r - a) := by
        let v : TimeInterval (a + b) := ⟨r, ha0.trans hra, hrt.trans t.property.2⟩
        change linearizedHeightWeakRHS φ₀ hφ s (a + b) G ψ v =
          linearizedHeightWeakRHS φ₀ hφ (s + a) b Q ψ (tailTime v hra)
        have htime : s + timeNNReal v = s + a + timeNNReal (tailTime v hra) := by
          apply Subtype.ext
          change (s : ℝ) + r = (s : ℝ) + a + (r - a)
          ring
        rw [linearizedHeightWeakRHS_at, linearizedHeightWeakRHS_at, hr v hra, htime]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_linearizedHeightWeakRHS φ₀ hφ s (a + b) G ψ).intervalIntegrable (μ := volume) 0 a)
        ((continuous_linearizedHeightWeakRHS φ₀ hφ s (a + b) G ψ).intervalIntegrable (μ := volume) a (t : ℝ))
      have hleft : (∫ r : ℝ in 0..(a : ℝ), F r) =
          ∫ r : ℝ in 0..(a : ℝ), F₁ r :=
        intervalIntegral.integral_congr_Ioo_of_le ha0 (fun r h => hL r h.1.le h.2.le)
      have hright : (∫ r : ℝ in (a : ℝ)..(t : ℝ), F r) =
          ∫ r : ℝ in 0..(τ : ℝ), F₂ r := by
        calc
          _ = ∫ r : ℝ in (a : ℝ)..(t : ℝ), F₂ (r - a) :=
            intervalIntegral.integral_congr_Ioo_of_le hat (fun r h => hR r h.1.le h.2.le)
          _ = _ := by
            change (∫ r : ℝ in (a : ℝ)..(t : ℝ), F₂ (r - a)) =
              ∫ r : ℝ in 0..((t : ℝ) - a), F₂ r
            simp only [sub_eq_add_neg, intervalIntegral.integral_comp_add_right, add_neg_cancel]
      have hp := hP.2.2 ψ (terminalTime a)
      have hq := hQ.2.2 ψ τ
      change _ = ∫ r : ℝ in 0..(a : ℝ), F₁ r at hp
      change _ = ∫ r : ℝ in 0..(τ : ℝ), F₂ r at hq
      rw [hr t hat, ← hsplit, hleft, hright, ← hp, ← hq]
      abel


end KS.Stability
