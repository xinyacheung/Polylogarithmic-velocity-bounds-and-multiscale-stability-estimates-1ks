import KS.Stability.PhysicalSpace.LinearizedHeightMeasurableTrueJets
import KS.Stability.PhysicalSpace.LinearizedHeightUnmollifiedEnergy

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace KS.Stability

set_option maxHeartbeats 1300000 in
/-- Identify the true jet on overlapping positive tails, including the
second spatial jet by injectivity of its distribution. -/
theorem actual_positive_elapsed_jet_agrees
    (s T : ℝ≥0) (P : C(TimeInterval T,H1)) (a : TimeInterval T)
    (Z : C(Ioc (0 : ℝ) (T : ℝ),H2)) (G J : Fin 3 → ℝ × ℝ → ℝ)
    (L : Fin 3 → C(Icc (timeNNReal a : ℝ) (T : ℝ),L2))
    (hZ : ∀ r : Ioc (0 : ℝ) (T : ℝ),
      h2ToL2 (Z r) = h1D1 (P ⟨r,⟨r.property.1.le,r.property.2⟩⟩))
    (hG : ∀ r : Ioc (0 : ℝ) (T : ℝ), ∀ x : ℝ,
      G 0 ((s : ℝ)+(r : ℝ),x) = (h1Representative (P ⟨r,⟨r.property.1.le,r.property.2⟩⟩) x).re ∧
      G 1 ((s : ℝ)+(r : ℝ),x) = (h2Representative0 (Z r) x).re ∧
      G 2 ((s : ℝ)+(r : ℝ),x) = (h2Representative1 (Z r) x).re)
    (hJ : ∀ j t, (fun x => J j (t,x)) =ᵐ[volume] fun x =>
      (L j (Set.projIcc (timeNNReal a : ℝ) (T : ℝ) a.property.2 (t-s)) x).re)
    (hL₀ : ∀ t, L 0 t = h1ToL2 (P (includeTimeIntervalFrom (timeNNReal a) T t)))
    (hL₁ : ∀ t, L 1 t = h1D1 (P (includeTimeIntervalFrom (timeNNReal a) T t)))
    (hL₂ : ∀ t, (L 2 t : 𝓢'(ℝ,ℂ)) = ∂_{(1 : ℝ)} (L 1 t : 𝓢'(ℝ,ℂ)))
    {t : ℝ} (ht : (s : ℝ)+(a : ℝ) < t) (htT : t ≤ (s : ℝ)+(T : ℝ)) :
    ∀ j, (fun x => G j (t,x)) =ᵐ[volume] fun x => J j (t,x) := by
  let d := timeNNReal a
  let r : Ioc (0 : ℝ) (T : ℝ) := ⟨t-s,⟨by linarith [a.property.1],by linarith⟩⟩
  let u : Icc (d : ℝ) (T : ℝ) := ⟨t-s,⟨by change (a : ℝ) ≤ t-s; linarith,by linarith⟩⟩
  have htEq : (s : ℝ)+(r : ℝ) = t := by dsimp [r]; ring
  have hu : Set.projIcc (d : ℝ) (T : ℝ) a.property.2 (t-s) = u :=
    Set.projIcc_of_mem a.property.2 u.property
  have htu : includeTimeIntervalFrom d T u = (⟨r,⟨r.property.1.le,r.property.2⟩⟩ : TimeInterval T) :=
    Subtype.ext rfl
  have hLZ : L 1 u = h2ToL2 (Z r) := by rw [hL₁,htu,hZ]
  have hLdZ : L 2 u = h2D1 (Z r) := by
    apply l2_toDistribution_injective
    change (L 2 u : 𝓢'(ℝ,ℂ)) = (h2D1 (Z r) : 𝓢'(ℝ,ℂ))
    rw [hL₂,hLZ,h2D1_toDistribution]
  intro j
  have h := hJ j t
  change (fun x => J j (t,x)) =ᵐ[volume] fun x => (L j (Set.projIcc (d : ℝ) (T : ℝ) a.property.2 (t-s)) x).re at h
  rw [hu] at h
  apply EventuallyEq.trans _ h.symm
  fin_cases j
  · change (fun x => G 0 (t,x)) =ᵐ[volume] fun x => (L 0 u x).re
    rw [hL₀,htu]
    filter_upwards [h1Representative_ae (P ⟨r,⟨r.property.1.le,r.property.2⟩⟩)] with x hx
    have hh := (hG r x).1
    rw [htEq] at hh
    exact hh.trans (congrArg Complex.re hx)
  · change (fun x => G 1 (t,x)) =ᵐ[volume] fun x => (L 1 u x).re
    rw [hLZ]
    filter_upwards [h2Representative0_ae (Z r)] with x hx
    have hh := (hG r x).2.1
    rw [htEq] at hh
    exact hh.trans (congrArg Complex.re hx)
  · change (fun x => G 2 (t,x)) =ᵐ[volume] fun x => (L 2 u x).re
    rw [hLdZ]
    filter_upwards [h2Representative1_ae (Z r)] with x hx
    have hh := (hG r x).2.2
    rw [htEq] at hh
    exact hh.trans (congrArg Complex.re hx)


end KS.Stability