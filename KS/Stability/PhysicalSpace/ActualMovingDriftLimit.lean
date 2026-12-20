import KS.Stability.Estimates.MovingGeometricStrongPairing
import KS.Stability.PhysicalSpace.LinearizedHeightCommutatorWindow

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ENNReal BigOperators Topology

namespace KS.Stability

private theorem absolute_weighted_commutator_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {W V C : Ω → ℝ} {ε E : ℝ} (hε : 0 < ε)
    (hW : Measurable W) (hV : Measurable V) (hC : Measurable C)
    (hWB : ∀ x, |W x| ≤ 1) (hV₂ : Integrable (fun x => (V x)^2) μ)
    (hC₂ : Integrable (fun x => (C x)^2) μ) (hSmall : (∫ x,(C x)^2 ∂μ) ≤ E*ε^2) :
    ‖∫ x,W x*V x*C x ∂μ‖ ≤ ε/2*((∫ x,(V x)^2 ∂μ)+E) := by
  let F := fun x => ε/2*(V x)^2+(2*ε)⁻¹*(C x)^2
  have hF : Integrable F μ := (hV₂.const_mul _).add (hC₂.const_mul _)
  have hBound (x : Ω) : ‖W x*V x*C x‖ ≤ F x := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    have hProd : |W x| * |V x| * |C x| ≤ |V x| * |C x| := by
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (hWB x) (abs_nonneg _)).trans_eq (one_mul _))
        (abs_nonneg _)
    apply hProd.trans
    have H := sq_nonneg (ε*|V x|-|C x|)
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at H
    dsimp only [F]
    apply (mul_le_mul_iff_right₀ (show 0 < 2*ε by positivity)).mp
    field_simp
    nlinarith only [H]
  have hNorm : Integrable (fun x => ‖W x*V x*C x‖) μ := by
    exact hF.mono' ((hW.mul hV).mul hC).norm.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hBound x)
  apply (norm_integral_le_integral_norm (f := fun x => W x*V x*C x) (μ := μ)).trans
  apply (integral_mono hNorm hF hBound).trans
  change (∫ x, ε/2*(V x)^2+(2*ε)⁻¹*(C x)^2 ∂μ) ≤ _
  rw [integral_add (hV₂.const_mul _) (hC₂.const_mul _),integral_const_mul,integral_const_mul]
  calc
    _ ≤ ε/2*(∫ x,(V x)^2 ∂μ)+(2*ε)⁻¹*(E*ε^2) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hSmall (by positivity))
    _ = _ := by field_simp

/-- The order-one weak drift commutator of the same moving primitive
vanishes on the true positive window. The actual finite exponential
energy weight and cutoff may be used for W, with |W| ≤ 1. -/
theorem IsPhysicalLinearizedHeight.moving_drift_pairing_tendsto_zero
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (p s₀ : ℝ)
    (a₀ b₀ : TimeInterval T) (ha₀ : 0 < (a₀ : ℝ)) (hab₀ : (a₀ : ℝ) ≤ b₀)
    (W : ℝ × ℝ → ℝ) (hW : Measurable W) (hWB : ∀ z, |W z| ≤ 1) :
    let a := (s : ℝ)+(a₀ : ℝ)
    let b := (s : ℝ)+(b₀ : ℝ)
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a b)).prod volume
    let x := fun z : ℝ × ℝ => z.2+p*(z.1-s₀)
    let u := fun t => projIcc 0 (T : ℝ) T.property (t-s)
    let ε := fun i : ℕ => (((i : ℝ)+1)⁻¹)
    let ρ := fun i => physicalLinearizedHeightMollifier (ε i) (by dsimp [ε]; positivity)
    let V := fun i => linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel (ρ i))
    let J := fun i (z : ℝ × ℝ) => V i ((s : ℝ)+(u z.1 : ℝ)) (x z)
    let C := fun i (z : ℝ × ℝ) => centeredLinearizedHeightDriftError (ρ i)
      (physicalKSHeightSlope φ hφ z.1) (fun y => ((h1D1 (P (u z.1))) y).re) (x z)
    Tendsto (fun i => ∫ z,W z*J i z*C i z ∂μ) atTop (𝓝 0) := by
  dsimp only
  let a := (s : ℝ)+(a₀ : ℝ)
  let b := (s : ℝ)+(b₀ : ℝ)
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a b)).prod volume
  let x := fun z : ℝ × ℝ => z.2+p*(z.1-s₀)
  let f := fun z : ℝ × ℝ => (z.1,x z)
  have hf : Continuous f := continuous_fst.prodMk
    (continuous_snd.add (continuous_const.mul (continuous_fst.sub continuous_const)))
  have hp : MeasurePreserving f μ μ := physicalMovingFrame_measurePreserving _ p s₀
  let u := fun t => projIcc 0 (T : ℝ) T.property (t-s)
  let ε := fun i : ℕ => (((i : ℝ)+1)⁻¹)
  have hε (i : ℕ) : 0 < ε i := by dsimp [ε]; positivity
  let ρ := fun i => physicalLinearizedHeightMollifier (ε i) (hε i)
  let V := fun i => linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel (ρ i))
  let J := fun i (z : ℝ × ℝ) => V i ((s : ℝ)+(u z.1 : ℝ)) (x z)
  let C := fun i (z : ℝ × ℝ) => centeredLinearizedHeightDriftError (ρ i)
    (physicalKSHeightSlope φ hφ z.1) (fun y => ((h1D1 (P (u z.1))) y).re) (x z)
  let j₀ : Fin 3 := 0
  obtain ⟨F,G,hG,_,_,_,_,hJ,hGL,hlim⟩ :=
    hP.mollified_moving_jets_strong_L2 φ hφ s T P₀ P p s₀ a₀ b₀ ha₀ hab₀
  have hJL (i : ℕ) : MemLp (J i) 2 μ := by
    simpa only [j₀,Fin.val_zero,iteratedDeriv_zero] using hJ i j₀
  have hJ₂ (i : ℕ) : Integrable (fun z => (J i z)^2) μ :=
    (memLp_two_iff_integrable_sq (hJL i).aestronglyMeasurable).mp (hJL i)
  have hOne : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) ∞ μ :=
    memLp_top_of_bound measurable_const.aestronglyMeasurable 1 (Eventually.of_forall fun _ => by simp)
  have hSq : Tendsto (fun i => ∫ z,(J i z)^2 ∂μ) atTop (𝓝 (∫ z,(G j₀ z)^2 ∂μ)) := by
    have H := physical_strong_sq_pairing μ (fun _ => 1) hOne
      J (G j₀) hJL (hGL j₀) (by simpa only [j₀,Fin.val_zero,iteratedDeriv_zero] using hlim j₀)
    simpa only [one_mul] using H
  obtain ⟨E,_,hCom⟩ := hP.centered_kernel_commutator_window φ hφ s T P₀ P a₀ b₀ ha₀ hab₀
  have hBounds (i : ℕ) : ‖∫ z,W z*J i z*C i z ∂μ‖ ≤ ε i/2*((∫ z,(J i z)^2 ∂μ)+E) := by
    obtain ⟨hc,hi,hn,hm,hε'⟩ := physicalLinearizedHeightMollifier_spec (ε i) (hε i)
    obtain ⟨C₀,hC₀,hCe,hC₂,hCe₂⟩ := hCom (ρ i) (ε i) hc hn hm hε'
    have hCmov : Integrable (fun z => (C₀ (f z))^2) μ :=
      hp.integrable_comp_of_integrable hC₂
    have hCe₂' : (∫ z,(C₀ (f z))^2 ∂μ) ≤ E*(ε i)^2 := by
      have H : (∫ z,(C₀ z)^2 ∂(Measure.map f μ)) = ∫ z,(C₀ (f z))^2 ∂μ :=
        MeasureTheory.integral_map_of_stronglyMeasurable hp.measurable
          (show StronglyMeasurable (fun z => (C₀ z)^2) from (hC₀.pow 2).stronglyMeasurable)
      rw [hp.map_eq] at H
      exact H.symm.trans_le hCe₂
    have ht : ∀ᵐ z ∂μ, z.1 ∈ Ioc a b := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Eventually.of_forall fun _ => ht
    have EQ : (∫ z,W z*J i z*C i z ∂μ) = ∫ z,W z*J i z*C₀ (f z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ht] with z hz
      have H : C₀ (f z) = C i z := hCe z.1 ⟨hz.1.le,hz.2⟩ (x z)
      rw [H]
    rw [EQ]
    have hJm : Measurable (J i) := by
      have H := hP.regularized_jet_joint_continuous φ hφ s T P₀ P (ρ i) hc 0
      simpa only [J,V,f,u,iteratedDeriv_zero,Function.comp_def] using (H.comp hf).measurable
    exact absolute_weighted_commutator_bound μ (hε i) hW hJm
      (hC₀.comp hf).measurable hWB (hJ₂ i) hCmov hCe₂'
  have hε₀ : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  apply squeeze_zero_norm hBounds
  simpa only [zero_div,zero_mul] using (hε₀.div_const 2).mul (hSq.add tendsto_const_nhds)


end KS.Stability
