import KS.Stability.Estimates.VanishCommutator
import KS.Stability.PhysicalSpace.LayerRegularizedFullLine
import KS.Stability.PhysicalSpace.LayerUnmollifiedTrace
import KS.Stability.PhysicalSpace.LinearizedHeightActualStrongJetLimit

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ENNReal Topology BigOperators

namespace KS.Stability

set_option maxHeartbeats 2000000 in
/-- Remove the spatial mollifier in the energy of the actual weak
primitive on a positive elapsed slab. Both physical time traces
and the signed material potential are retained. The final density
uses the actual second weak derivative of the same primitive. -/
theorem IsPhysicalLinearizedHeight.unmollified_layer_energy_positive_elapsed {k : ℕ}
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (a₀ c₀ : TimeInterval T)
    (ha₀ : 0 < (a₀ : ℝ)) (hac₀ : (a₀ : ℝ) ≤ c₀)
    (h θ : Fin k → ℝ) (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) :
    let a := (s : ℝ)+(a₀ : ℝ)
    let c := (s : ℝ)+(c₀ : ℝ)
    let hac : a ≤ c := add_le_add (le_refl _) hac₀
    let d := timeNNReal a₀
    let ud := fun t : ℝ => Set.projIcc (d : ℝ) (T : ℝ) a₀.property.2 (t-s)
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
    let b := fun t x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) t x
    let F := physicalLayerWeakJetCoefficients φ₀ hφ h θ hac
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
  let b := fun t x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) t x
  let F := physicalLayerWeakJetCoefficients φ₀ hφ h θ hac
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
  obtain ⟨hbm,ham,hqm,hmm⟩ := physicalLayerWeakJetCoefficients_measurable φ₀ hφ h θ hh ha hac
  obtain ⟨B,hB,hcap⟩ := physicalLayerWeakJetCoefficients_ae_bounded φ₀ hφ h θ hh ha hac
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
    exact hP.regularized_layer_full_line_energy φ₀ hφ s T hs P₀ P (ρ n) (ε n) hc hi hp hm hsupp
      a₀ c₀ ha₀ hac₀ h θ hh hθ
  choose C hC hC₂ hCe hEnergy using hFull
  let f := fun p => Real.exp (-2*F.1 p)
  have hdrift : Tendsto (fun n => ∫ p, f p*(J n 0 p)*C n p ∂μ) atTop (𝓝 0) := by
    obtain ⟨B,_,hcap⟩ := all_rectangle_commutators φ₀ hφ s T P₀ P hP a₀ c₀ ha₀ hac₀
    have hc (n : ℕ) := by
      obtain ⟨hc,_,hp,hm,hsupp⟩ := hρ n
      exact hcap (ρ n) (ε n) hc hp hm hsupp (C n) (hCe n)
    have hw : MemLp f ∞ μ := by
      apply memLp_top_of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul hbm)).aestronglyMeasurable 1
      refine Eventually.of_forall fun p => ?_
      change ‖Real.exp (-2*F.1 p)‖ ≤ 1
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have H := physicalKSLayerWeight_nonneg φ₀ hφ h θ hh hθ
        (ha.trans_le (Set.projIcc a c hac p.1).property.1) p.2
      change 0 ≤ F.1 p at H
      linarith
    have ht : Tendsto ε atTop (𝓝 0) := by
      simpa only [ε,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact vanish_commutator μ f hw _ C (G 0) (fun n => hJ n 0)
      (fun n => (hc n).1) (hG₂ 0) (hL₂ 0) ε ht B (fun n => (hc n).2)
  have hEnd (t : TimeInterval T) : Tendsto (fun n => Eρ n t) atTop (𝓝 (E t)) := by
    have H := physicalLayer_unsmoothed_trace φ₀ hφ s T P₀ P hP t
      (add_pos_of_pos_of_nonneg hs t.property.1) h θ hh hθ
    have heq : (∫ x, (Real.exp (-b ((s : ℝ)+(t : ℝ)) x)*((h1ToL2 (P t)) x).re)^2/2) = E t := by
      apply integral_congr_ae
      filter_upwards [h1Representative_ae (P t)] with x hx
      rw [hx]
    rw [← heq]
    exact H
  have hsum : Tendsto (fun n => A (J n) + ∫ p, f p*(J n 0 p)*C n p ∂μ)
      atTop (𝓝 (A G)) := by simpa only [add_zero] using hAlim.add hdrift
  exact tendsto_nhds_unique (hsum.congr hEnergy) ((hEnd c₀).sub (hEnd a₀))


end KS.Stability
