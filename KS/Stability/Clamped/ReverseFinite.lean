import KS.Stability.Clamped.FinitePairing
import KS.Stability.Clamped.PhysicalUniformEnergy

open Set MeasureTheory
open scoped NNReal ContDiff Topology BigOperators
namespace KS.Stability
variable {T : ℝ≥0} {n : ℕ}

/-- Integrated finite-section energy for an actual coefficient path. This
lemma also applies to the time-reflected transpose of that same path. -/
theorem reverse_section_integrated
    (d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (a : Fin n → Fin n → C(TimeInterval T, ℝ))
    (b : Fin n → ℝ → ℝ) (hb : ∀ i, ContDiff ℝ 2 (b i))
    (k : ℝ)
    (hQ : ∀ (t : TimeInterval T) (c : Fin n → ℝ),
      2 * (∑ i, c i * ∑ j, a i j t * c j) +
        (d t)⁻¹^4 * (∫ y in (0:ℝ)..1, (∑ i, c i * iteratedDeriv 2 (b i) y)^2) ≤
          k * ∑ i, (c i)^2)
    (X : ℝ → Fin n → ℝ)
    (hX : ∀ (t : TimeInterval T) i,
      HasDerivAt (fun r => X r i) (∑ j, a i j t * X t.val j) t.val) :
    ∀ t : TimeInterval T,
      Real.exp (-k*t.val) * (∑ i, (X t.val i)^2) +
        (∫ r in (0:ℝ)..t.val, Real.exp (-k*r) *
          ((d (projIcc 0 T.val T.property r))⁻¹^4 *
            ∫ y in (0:ℝ)..1,
              (∑ i, X (projIcc 0 T.val T.property r).val i * iteratedDeriv 2 (b i) y)^2)) ≤
        ∑ i, (X 0 i)^2 := by
  let θ := projIcc 0 T.val T.property
  let E := fun r => ∑ i, (X r i)^2
  let D := fun r => 2 * ∑ i, X r i * ∑ j, a i j (θ r) * X r j
  let V := fun (t : TimeInterval T) y => ∑ i, X t.val i * iteratedDeriv 2 (b i) y
  have HC (i : Fin n) : Continuous (fun t : TimeInterval T => X t.val i) :=
    continuous_iff_continuousAt.mpr (fun t =>
      (hX t i).continuousAt.comp continuous_subtype_val.continuousAt)
  have HV : Continuous V.uncurry :=
    continuous_finsetSum _ (fun i _ => ((HC i).comp continuous_fst).mul
      (((hb i).continuous_iteratedDeriv' 2).comp continuous_snd))
  let G₀ : C(TimeInterval T, ℝ) :=
    ⟨fun t => (d t)⁻¹^4 * ∫ y in (0:ℝ)..1, (V t y)^2,
      ((d.continuous.inv₀ (fun t => (hd t).ne')).pow 4).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := volume) (HV.pow 2) 0 1)⟩
  let G : C(ℝ, ℝ) := ⟨fun r => G₀ (θ r), G₀.continuous.comp continuous_projIcc⟩
  have dE (r : ℝ) (hr : r ∈ Icc 0 T.val) : HasDerivAt E (D r) r := by
    let t : TimeInterval T := ⟨r, hr⟩
    change HasDerivAt E (2 * ∑ i, X r i * ∑ j, a i j (θ r) * X r j) r
    rw [show θ r = t from projIcc_of_mem T.property hr]
    exact coefficient_energy_derivative X r _ (hX t)
  have bound (r : ℝ) (hr : r ∈ Icc 0 T.val) : D r + G r ≤ k * E r := by
    let t : TimeInterval T := ⟨r, hr⟩
    change 2 * (∑ i, X r i * ∑ j, a i j (θ r) * X r j) +
      (d (θ r))⁻¹^4 * (∫ y in (0:ℝ)..1, (V (θ r) y)^2) ≤ _
    rw [show θ r = t from projIcc_of_mem T.property hr]
    exact hQ t (X r)
  intro t
  exact section_integrated_energy T.val k T.property E D G dE bound t.val t.property

end KS.Stability
