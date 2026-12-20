import KS.Stability.Estimates.VanishCommutator
import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedFullLine
import KS.Stability.PhysicalSpace.LinearizedHeightUnmollifiedTrace

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ENNReal Topology

namespace KS.Stability

set_option maxHeartbeats 1300000 in
/-- Remove the spatial mollifier in the energy of the actual weak
primitive on a positive elapsed slab. Both physical time traces
and the signed material potential are retained. The final density
uses the actual second weak derivative of the same primitive. -/
theorem IsPhysicalLinearizedHeight.unmollified_energy_positive_elapsed
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (a₀ c₀ : TimeInterval T)
    (ha₀ : 0 < (a₀ : ℝ)) (hac₀ : (a₀ : ℝ) ≤ c₀) {h θ : ℝ} (hh : 0 < h) :
    let a := (s : ℝ)+(a₀ : ℝ)
    let c := (s : ℝ)+(c₀ : ℝ)
    let hac : a ≤ c := add_le_add (le_refl _) hac₀
    let d := timeNNReal a₀
    let ud := fun t : ℝ => Set.projIcc (d : ℝ) (T : ℝ) a₀.property.2 (t-s)
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
    let b := physicalKSHeightWeight φ₀ hφ h θ
    let F := physicalWeakJetCoefficients φ₀ hφ h θ hac
    let E := fun t : TimeInterval T =>
      ∫ x, (Real.exp (-b ((s : ℝ)+(t : ℝ)) x)*(h1Representative (P t) x).re)^2/2
    ∃ (L : Fin 3 → C(Icc (d : ℝ) (T : ℝ),L2)) (G : Fin 3 → ℝ × ℝ → ℝ),
      (∀ j, Continuous (G j) ∧ Integrable (fun p => (G j p)^2) μ) ∧
      (∀ j t, (fun x => G j (t,x)) =ᵐ[volume] fun x => (L j (ud t) x).re) ∧
      (∀ t, L 0 t = h1ToL2 (P (includeTimeIntervalFrom d T t))) ∧
      (∀ t, L 1 t = h1D1 (P (includeTimeIntervalFrom d T t))) ∧
      (∀ t, (L 2 t : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (L 1 t : 𝓢'(ℝ, ℂ))) ∧
      ∫ p, linearizedHeightWeakJetDensity (F.1 p) (F.2.1 p) (F.2.2.1 p) (F.2.2.2 p)
        (G 0 p) (G 1 p) (G 2 p) ∂μ = E c₀-E a₀ := by
  dsimp only
  let a := (s : ℝ)+(a₀ : ℝ)
  let c := (s : ℝ)+(c₀ : ℝ)
  have hac : a ≤ c := add_le_add (le_refl _) hac₀
  have ha : 0 < a := add_pos_of_pos_of_nonneg hs a₀.property.1
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
  let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
  let b := physicalKSHeightWeight φ₀ hφ h θ
  let F := physicalWeakJetCoefficients φ₀ hφ h θ hac
  let E := fun t : TimeInterval T =>
    ∫ x, (Real.exp (-b ((s : ℝ)+(t : ℝ)) x)*(h1Representative (P t) x).re)^2/2
  let ε := fun n : ℕ => (((n : ℝ)+1)⁻¹)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let ρ := fun n => physicalLinearizedHeightMollifier (ε n) (hε n)
  let V := fun n => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel (ρ n))
  let J := fun n (j : Fin 3) (p : ℝ × ℝ) => iteratedDeriv (j : ℕ) (V n ((s : ℝ)+(u p.1 : ℝ))) p.2
  let Eρ := fun n (t : TimeInterval T) =>
    ∫ x, (Real.exp (-b ((s : ℝ)+(t : ℝ)) x)*V n ((s : ℝ)+(t : ℝ)) x)^2/2
  have hρ (n : ℕ) := physicalLinearizedHeightMollifier_spec (ε n) (hε n)
  obtain ⟨L,G,hG,hmatch,hL₀,hL₁,hLd,hJ,hG₂,hL₂⟩ :=
    hP.mollified_jets_strong_L2 φ₀ hφ s T P₀ P a₀ c₀ ha₀ hac₀
  refine ⟨L,G,hG,hmatch,hL₀,hL₁,hLd,?_⟩
  let A := fun (J' : Fin 3 → ℝ × ℝ → ℝ) => ∫ p,
    linearizedHeightWeakJetDensity (F.1 p) (F.2.1 p) (F.2.2.1 p) (F.2.2.2 p)
      (J' 0 p) (J' 1 p) (J' 2 p) ∂μ
  change A G = E c₀-E a₀
  obtain ⟨hbm,ham,hqm,hmm⟩ := physicalWeakJetCoefficients_measurable φ₀ hφ (θ := θ) hh ha hac
  obtain ⟨B,hB,hcap⟩ := physicalWeakJetCoefficients_ae_bounded φ₀ hφ (θ := θ) hh ha hac
  let JLp := fun n (j : Fin 3) => (hJ n j).toLp (J n j)
  let GLp := fun j : Fin 3 => (hG₂ j).toLp (G j)
  have hAlim : Tendsto (fun n => A (J n)) atTop (𝓝 (A G)) := by
    have H := bounded_weak_jet_limit μ F.1 F.2.1 F.2.2.1 F.2.2.2
      hbm ham hqm hmm B hcap JLp GLp hL₂
    have he (f : Fin 3 → ℝ × ℝ → ℝ) (hf : ∀ j, MemLp (f j) 2 μ) :
        (∫ p, linearizedHeightWeakJetDensity (F.1 p) (F.2.1 p) (F.2.2.1 p) (F.2.2.2 p)
          ((hf 0).toLp (f 0) p) ((hf 1).toLp (f 1) p) ((hf 2).toLp (f 2) p) ∂μ) = A f := by
      apply integral_congr_ae
      filter_upwards [(hf 0).coeFn_toLp, (hf 1).coeFn_toLp, (hf 2).coeFn_toLp] with p h₀ h₁ h₂
      rw [h₀,h₁,h₂]
    dsimp only at H
    rw [← he G hG₂]
    exact H.congr (fun n => he (J n) (hJ n))
  let U := physicalKSHeightSlope φ₀ hφ
  let err := fun n t x => centeredLinearizedHeightDriftError (ρ n) (U t)
    (fun y => ((h1D1 (P (u t))) y).re) x
  have hFull (n : ℕ) : ∃ C : ℝ × ℝ → ℝ, Continuous C ∧ Integrable (fun p => (C p)^2) μ ∧
      (∀ t ∈ Icc a c, ∀ x, C (t,x) = err n t x) ∧
      A (J n) + (∫ p, Real.exp (-2*F.1 p)*(J n 0 p)*C p ∂μ) = Eρ n c₀ - Eρ n a₀ := by
    obtain ⟨hc,hi,hp,hm,hsupp⟩ := hρ n
    exact hP.regularized_full_line_energy φ₀ hφ s T hs P₀ P (ρ n) (ε n) hc hi hp hm hsupp
      a₀ c₀ ha₀ hac₀ (θ := θ) hh
  choose C hC hC₂ hCe hEnergy using hFull
  let f := fun p => Real.exp (-2*F.1 p)
  have hdrift : Tendsto (fun n => ∫ p, f p*(J n 0 p)*C n p ∂μ) atTop (𝓝 0) := by
    have H := actual_mollified_commutator_pairing φ₀ hφ s T P₀ P hP
      a₀ c₀ ha₀ hac₀ (θ := θ) hh
    simpa only [f,J,Fin.val_zero,iteratedDeriv_zero] using H C hCe (fun n => hJ n 0) (GLp 0) (hL₂ 0)
  have hEnd (t : TimeInterval T) : Tendsto (fun n => Eρ n t) atTop (𝓝 (E t)) :=
    hP.mollified_energy_trace_tendsto φ₀ hφ s T hs P₀ P t (θ := θ) hh
  have hsum : Tendsto (fun n => A (J n) + ∫ p, f p*(J n 0 p)*C n p ∂μ)
      atTop (𝓝 (A G)) := by simpa only [add_zero] using hAlim.add hdrift
  exact tendsto_nhds_unique (hsum.congr hEnergy) ((hEnd c₀).sub (hEnd a₀))


end KS.Stability
