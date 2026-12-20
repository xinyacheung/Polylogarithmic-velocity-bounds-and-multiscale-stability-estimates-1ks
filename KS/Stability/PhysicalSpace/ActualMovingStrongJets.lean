import KS.Stability.PhysicalSpace.LinearizedHeightActualStrongJetLimit
import Mathlib.MeasureTheory.Group.Prod

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ENNReal Topology

namespace KS.Stability

/-- A straight observation frame preserves the same physical time slab
and the spatial Lebesgue measure on each slice. -/
theorem physicalMovingFrame_measurePreserving (ν : Measure ℝ) (p s₀ : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1,z.2+p*(z.1-s₀)))
      (ν.prod volume) (ν.prod volume) := by
  let f := fun z : ℝ × ℝ => (z.1,z.2+p*(z.1-s₀))
  have hm : Measurable f := measurable_fst.prodMk
    (measurable_snd.add (measurable_const.mul (measurable_fst.sub measurable_const)))
  refine ⟨hm,Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hm hS,Measure.prod_apply (hm hS),Measure.prod_apply hS]
  apply lintegral_congr
  intro t
  change volume ((fun x : ℝ => x+p*(t-s₀)) ⁻¹' (Prod.mk t ⁻¹' S)) = volume (Prod.mk t ⁻¹' S)
  rw [measure_preimage_add_right]

/-- Pull the three actual strong spatial-jet limits to the Galilean
frame. The weak second derivative is still that of the same P. -/
theorem IsPhysicalLinearizedHeight.mollified_moving_jets_strong_L2
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (p s₀ : ℝ)
    (a₀ c₀ : TimeInterval T) (ha₀ : 0 < (a₀ : ℝ)) (hac₀ : (a₀ : ℝ) ≤ c₀) :
    let a := (s : ℝ)+(a₀ : ℝ)
    let c := (s : ℝ)+(c₀ : ℝ)
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
    let u := fun t : ℝ => projIcc 0 (T : ℝ) T.property (t-s)
    let ε := fun n : ℕ => (((n : ℝ)+1)⁻¹)
    let ρ := fun n => physicalLinearizedHeightMollifier (ε n) (by dsimp [ε]; positivity)
    let V := fun n => linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel (ρ n))
    let J := fun n (j : Fin 3) (z : ℝ × ℝ) =>
      iteratedDeriv (j : ℕ) (V n ((s : ℝ)+(u z.1 : ℝ))) (z.2+p*(z.1-s₀))
    let d := timeNNReal a₀
    let ud := fun t : ℝ => projIcc (d : ℝ) (T : ℝ) a₀.property.2 (t-s)
    ∃ (F : Fin 3 → C(Icc (d : ℝ) (T : ℝ),L2)) (G : Fin 3 → ℝ × ℝ → ℝ),
      (∀ j, Continuous (G j) ∧ Integrable (fun z => (G j z)^2) μ) ∧
      (∀ j t, (fun x => G j (t,x)) =ᵐ[volume] fun x => (F j (ud t) (x+p*(t-s₀))).re) ∧
      (∀ t, F 0 t = h1ToL2 (P (includeTimeIntervalFrom d T t))) ∧
      (∀ t, F 1 t = h1D1 (P (includeTimeIntervalFrom d T t))) ∧
      (∀ t, (F 2 t : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (F 1 t : 𝓢'(ℝ, ℂ))) ∧
      ∃ (hJ : ∀ n j, MemLp (J n j) 2 μ) (hG : ∀ j, MemLp (G j) 2 μ),
        ∀ j, Tendsto (fun n => (hJ n j).toLp (J n j)) atTop (𝓝 ((hG j).toLp (G j))) := by
  dsimp only
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc ((s : ℝ)+(a₀ : ℝ)) ((s : ℝ)+(c₀ : ℝ)))).prod volume
  let f := fun z : ℝ × ℝ => (z.1,z.2+p*(z.1-s₀))
  have hC : Continuous f := continuous_fst.prodMk
    (continuous_snd.add (continuous_const.mul (continuous_fst.sub continuous_const)))
  have hp : MeasurePreserving f μ μ := physicalMovingFrame_measurePreserving _ p s₀
  obtain ⟨F,G,hG,hmatch,hF₀,hF₁,hF₂,hJ,hG₂,hlim⟩ :=
    hP.mollified_jets_strong_L2 φ hφ s T P₀ P a₀ c₀ ha₀ hac₀
  refine ⟨F,fun j => G j ∘ f,?_,?_,hF₀,hF₁,hF₂,fun n j => (hJ n j).comp_measurePreserving hp,
    fun j => (hG₂ j).comp_measurePreserving hp,?_⟩
  · intro j
    have hi : Integrable (fun z => (G j z)^2) μ := (hG j).2
    exact ⟨(hG j).1.comp hC,hp.integrable_comp_of_integrable hi⟩
  · intro j t
    exact (hmatch j t).comp_tendsto
      (measurePreserving_add_right (volume : Measure ℝ) (p*(t-s₀))).quasiMeasurePreserving.tendsto_ae
  · intro j
    let hFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    exact ((Lp.isometry_compMeasurePreserving (p := (2 : ℝ≥0∞)) hp).continuous.tendsto _).comp (hlim j)


end KS.Stability
