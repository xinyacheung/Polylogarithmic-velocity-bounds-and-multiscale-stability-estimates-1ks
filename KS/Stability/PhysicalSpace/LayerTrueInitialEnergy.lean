import KS.Stability.PhysicalSpace.LayerMovingTrace
import KS.Stability.PhysicalSpace.LayerUnmollifiedEnergy
import KS.Stability.PhysicalSpace.LinearizedHeightElapsedRestriction
import KS.Stability.PhysicalSpace.LinearizedHeightWeakJetInitialTrace
import KS.Stability.PhysicalSpace.LinearizedHeightTrueJetOverlap
import KS.Stability.PhysicalSpace.LinearizedHeightLowJets

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators

namespace KS.Stability

set_option maxHeartbeats 2300000 in
/-- The signed full-line energy of the actual integral tangent through its
initial trace. The physical starting time is positive, while elapsed time
may be zero. Square integrability of the second jet follows from the energy. -/
theorem IsPhysicalLinearizedHeight.unmollified_layer_energy_from_initial {k : ℕ}
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (c₀ : TimeInterval T)
    (hc₀ : 0 < (c₀ : ℝ)) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) :
    let c := (s : ℝ)+(c₀ : ℝ)
    let hsc : (s : ℝ) ≤ c := le_add_of_nonneg_right c₀.property.1
    let μ := ((volume : Measure ℝ).restrict (Ioc (s : ℝ) c)).prod (volume : Measure ℝ)
    let F := physicalLayerWeakJetCoefficients φ hφ h θ hsc
    let E := fun t : TimeInterval T => ∫ x,
      (Real.exp (-(∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) ((s : ℝ)+(t : ℝ)) x)) *
        (h1Representative (P t) x).re)^2/2
    ∃ (Z : C(Ioc (0 : ℝ) (T : ℝ),H2)) (G : Fin 3 → ℝ × ℝ → ℝ),
      (∀ r : Ioc (0 : ℝ) (T : ℝ),
        h2ToL2 (Z r) = h1D1 (P ⟨r,⟨r.property.1.le,r.property.2⟩⟩)) ∧
      (∀ j, Measurable (G j) ∧ MemLp (G j) 2 μ) ∧
      (∀ r : Ioc (0 : ℝ) (T : ℝ), ∀ x : ℝ,
        G 0 ((s : ℝ)+(r : ℝ),x) = (h1Representative (P ⟨r,⟨r.property.1.le,r.property.2⟩⟩) x).re ∧
        G 1 ((s : ℝ)+(r : ℝ),x) = (h2Representative0 (Z r) x).re ∧
        G 2 ((s : ℝ)+(r : ℝ),x) = (h2Representative1 (Z r) x).re) ∧
      (∫ p, linearizedHeightWeakJetDensity (F.1 p) (F.2.1 p) (F.2.2.1 p) (F.2.2.2 p)
        (G 0 p) (G 1 p) (G 2 p) ∂μ) = E c₀-E (initialTime T) := by
  dsimp only
  let c := (s : ℝ)+(c₀ : ℝ)
  have hsc : (s : ℝ) ≤ c := le_add_of_nonneg_right c₀.property.1
  let μ := ((volume : Measure ℝ).restrict (Ioc (s : ℝ) c)).prod (volume : Measure ℝ)
  let F := physicalLayerWeakJetCoefficients φ hφ h θ hsc
  let E := fun t : TimeInterval T => ∫ x,
    (Real.exp (-(∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) ((s : ℝ)+(t : ℝ)) x)) *
      (h1Representative (P t) x).re)^2/2
  obtain ⟨Z,G,hZ,hGm,hG⟩ := hP.exists_measurable_positive_elapsed_jet φ hφ s T P₀ P
  obtain ⟨h₀,h₁⟩ := actual_positive_elapsed_low_jets_memLp s T P c₀ Z G hZ hGm hG
  let r := fun n : ℕ => (c₀ : ℝ)/((n : ℝ)+1)
  have hr (n : ℕ) : 0 < r n := div_pos hc₀ (by positivity)
  have hrc (n : ℕ) : r n ≤ c₀ := div_le_self hc₀.le (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hrr : Antitone r := by
    intro n m hnm
    exact div_le_div_of_nonneg_left hc₀.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hr₀ : Tendsto r atTop (𝓝 0) := by
    have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c₀ : ℝ)
    simpa only [r,div_eq_mul_inv,one_mul,mul_zero] using H
  let a₀ := fun n => (⟨r n,⟨(hr n).le,(hrc n).trans c₀.property.2⟩⟩ : TimeInterval T)
  let a := fun n => (s : ℝ)+r n
  let S := fun n => Ioc (a n) c ×ˢ (univ : Set ℝ)
  obtain ⟨hS,hmono,hcover,hrestrict⟩ := positive_elapsed_product_exhaustion
    (c := c) (a := a) (fun n => le_add_of_nonneg_right (hr n).le)
    (fun _ _ hn => add_le_add (le_refl (s : ℝ)) (hrr hn)) (by simpa only [add_zero] using hr₀.const_add (s : ℝ))
  have hEn : Tendsto (fun n => E c₀-E (a₀ n)) atTop (𝓝 (E c₀-E (initialTime T))) := by
    have hsub : Tendsto a₀ atTop (𝓝 (initialTime T)) := by
      apply tendsto_subtype_rng.mpr
      exact hr₀
    exact tendsto_const_nhds.sub
      ((physicalLayer_trace_time_continuous φ hφ s T hs P h θ hh hθ).tendsto _ |>.comp hsub)
  have hlocal (n : ℕ) : MemLp (G 2) 2 (μ.restrict (S n)) ∧
      (∫ p in S n, linearizedHeightWeakJetDensity (F.1 p) (F.2.1 p) (F.2.2.1 p) (F.2.2.2 p)
        (G 0 p) (G 1 p) (G 2 p) ∂μ) = E c₀-E (a₀ n) := by
    let μn := ((volume : Measure ℝ).restrict (Ioc (a n) c)).prod (volume : Measure ℝ)
    have hanc : a n ≤ c := add_le_add (le_refl (s : ℝ)) (hrc n)
    let Fn := physicalLayerWeakJetCoefficients φ hφ h θ hanc
    obtain ⟨L,J,hJ,hmatch,hL₀,hL₁,hL₂,henergy⟩ :=
      hP.unmollified_layer_energy_positive_elapsed φ hφ s T hs P₀ P (a₀ n) c₀ (hr n) (hrc n) h θ hh hθ
    have hJG (j : Fin 3) : G j =ᵐ[μn] J j := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hGm j) (hJ j).1.measurable)).mpr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact actual_positive_elapsed_jet_agrees s T P (a₀ n) Z G J L hZ hG hmatch hL₀ hL₁ hL₂
        ht.1 (ht.2.trans (add_le_add (le_refl (s : ℝ)) c₀.property.2)) j
    have hcoef : ∀ᵐ p ∂μn, Fn.1 p = F.1 p ∧ Fn.2.1 p = F.2.1 p ∧
        Fn.2.2.1 p = F.2.2.1 p ∧ Fn.2.2.2 p = F.2.2.2 p := by
      have ha_mem : ∀ᵐ p ∂μn, p.1 ∈ Ioc (a n) c := by
        apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).mpr
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact Eventually.of_forall fun _ => ht
      filter_upwards [ha_mem] with p hp
      exact physicalLayerWeakJetCoefficients_eq_on_overlap φ hφ h θ hanc hsc ⟨hp.1.le,hp.2⟩
        ⟨(le_add_of_nonneg_right (hr n).le).trans hp.1.le,hp.2⟩ p.2
    have hh₂ : MemLp (J 2) 2 μn :=
      (memLp_two_iff_integrable_sq (hJ 2).1.measurable.aestronglyMeasurable).mpr (hJ 2).2
    rw [hrestrict n]
    refine ⟨hh₂.ae_eq (hJG 2).symm,?_⟩
    refine (integral_congr_ae ?_).trans henergy
    filter_upwards [hcoef,hJG 0,hJG 1,hJG 2] with p hp h0 h1 h2
    rw [← hp.1,← hp.2.1,← hp.2.2.1,← hp.2.2.2,h0,h1,h2]
  obtain ⟨hb,hA,hH,hm⟩ := physicalLayerWeakJetCoefficients_measurable φ hφ h θ hh hs hsc
  obtain ⟨K,_,hK⟩ := physicalLayerWeakJetCoefficients_ae_bounded φ hφ h θ hh hs hsc
  obtain ⟨h₂,hfinal⟩ := weak_jet_energy_extend_from_positive_tail μ S hS hmono hcover
    F.1 F.2.1 F.2.2.1 F.2.2.2 (G 0) (G 1) (G 2) hb hA hH hm (hGm 0) (hGm 1) (hGm 2)
    K hK h₀ h₁ (fun n => (hlocal n).1) _ _ hEn (fun n => (hlocal n).2)
  refine ⟨Z,G,hZ,?_,hG,hfinal⟩
  intro j
  fin_cases j
  · exact ⟨hGm 0,h₀⟩
  · exact ⟨hGm 1,h₁⟩
  · exact ⟨hGm 2,h₂⟩


end KS.Stability