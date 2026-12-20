import KS.Stability.PhysicalSpace.LinearizedHeightMollifier
import KS.Stability.PhysicalSpace.LinearizedHeightActualWindowConvergence
import KS.Stability.Estimates.StrongJetPairing

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ENNReal Topology

namespace KS.Stability

/-- Along the explicit normalized mollifiers, the three spatial jets
of the real regularized primitive converge in the actual slab L² space.
The length estimate is for this fixed physical slab. -/
theorem IsPhysicalLinearizedHeight.mollified_jets_strong_L2
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P)
    (a₀ c₀ : TimeInterval T) (ha₀ : 0 < (a₀ : ℝ)) (_hac₀ : (a₀ : ℝ) ≤ c₀) :
    let a := (s : ℝ)+(a₀ : ℝ)
    let c := (s : ℝ)+(c₀ : ℝ)
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
    let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
    let ε := fun n : ℕ => (((n : ℝ)+1)⁻¹)
    let ρ := fun n => physicalLinearizedHeightMollifier (ε n) (by dsimp [ε]; positivity)
    let V := fun n => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel (ρ n))
    let J := fun n (j : Fin 3) (p : ℝ × ℝ) => iteratedDeriv (j : ℕ) (V n ((s : ℝ)+(u p.1 : ℝ))) p.2
    let d := timeNNReal a₀
    let ud := fun t : ℝ => Set.projIcc (d : ℝ) (T : ℝ) a₀.property.2 (t-s)
    ∃ (F : Fin 3 → C(Icc (d : ℝ) (T : ℝ),L2)) (G : Fin 3 → ℝ × ℝ → ℝ),
      (∀ j, Continuous (G j) ∧ Integrable (fun p => (G j p)^2) μ) ∧
      (∀ j t, (fun x => G j (t,x)) =ᵐ[volume] fun x => (F j (ud t) x).re) ∧
      (∀ t, F 0 t = h1ToL2 (P (includeTimeIntervalFrom d T t))) ∧
      (∀ t, F 1 t = h1D1 (P (includeTimeIntervalFrom d T t))) ∧
      (∀ t, (F 2 t : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (F 1 t : 𝓢'(ℝ, ℂ))) ∧
      ∃ (hJ : ∀ n j, MemLp (J n j) 2 μ) (hG : ∀ j, MemLp (G j) 2 μ),
        ∀ j, Tendsto (fun n => (hJ n j).toLp (J n j)) atTop (𝓝 ((hG j).toLp (G j))) := by
  dsimp only
  let a := (s : ℝ)+(a₀ : ℝ)
  let c := (s : ℝ)+(c₀ : ℝ)
  let ν : Measure ℝ := volume.restrict (Ioc a c)
  let μ : Measure (ℝ × ℝ) := ν.prod volume
  let d := timeNNReal a₀
  have hd : 0 < d := ha₀
  have hdT : d ≤ T := a₀.property.2
  let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
  let ud := fun t : ℝ => Set.projIcc (d : ℝ) (T : ℝ) hdT (t-s)
  let ε := fun n : ℕ => (((n : ℝ)+1)⁻¹)
  let ρ := fun n => physicalLinearizedHeightMollifier (ε n) (by dsimp [ε]; positivity)
  let V := fun n => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel (ρ n))
  let J := fun n (j : Fin 3) (p : ℝ × ℝ) => iteratedDeriv (j : ℕ) (V n ((s : ℝ)+(u p.1 : ℝ))) p.2
  let Jd := fun n (j : Fin 3) (p : ℝ × ℝ) => iteratedDeriv (j : ℕ) (V n ((s : ℝ)+(ud p.1 : ℝ))) p.2
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hρ (n : ℕ) := physicalLinearizedHeightMollifier_spec (ε n) (hε n)
  obtain ⟨F,G,hG,hmatch,hF₀,hF₁,hFderiv,hsmall⟩ :=
    hP.actual_three_jets_window_L2 φ₀ hφ s T d hd hdT P₀ P a c
  have hJ (n : ℕ) (j : Fin 3) : MemLp (J n j) 2 μ := by
    obtain ⟨hc,hi,_,_,_⟩ := hρ n
    have hh := hP.regularized_jet_joint_continuous φ₀ hφ s T P₀ P (ρ n) hc (j : ℕ)
    apply (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mpr
    exact hP.regularized_jet_window_sq_integrable φ₀ hφ s T P₀ P (ρ n) hc hi (j : ℕ) a c
  have hG₂ (j : Fin 3) : MemLp (G j) 2 μ :=
    (memLp_two_iff_integrable_sq (hG j).1.aestronglyMeasurable).mpr (hG j).2
  refine ⟨F,G,hG,hmatch,hF₀,hF₁,hFderiv,hJ,hG₂,?_⟩
  have hdom : ∀ᵐ p ∂μ, p.1 ∈ Ioc a c :=
    (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ∈ Ioc a c)
      (measurableSet_Ioc.preimage measurable_fst)).mpr
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Eventually.of_forall fun _ => ht)
  have heq (t : ℝ) (ht : t ∈ Ioc a c) : (u t : ℝ) = (ud t : ℝ) := by
    have hdmem : t-(s : ℝ) ∈ Icc (d : ℝ) (T : ℝ) := by
      have h₀ : (d : ℝ) = a₀ := rfl
      have hc : t ≤ (s : ℝ)+(c₀ : ℝ) := ht.2
      have ha : (s : ℝ)+(a₀ : ℝ) ≤ t := ht.1.le
      exact ⟨by linarith, by linarith [c₀.property.2]⟩
    have hmem : t-(s : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) :=
      ⟨d.property.trans hdmem.1,hdmem.2⟩
    exact (congrArg Subtype.val
      (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property hmem)).trans
      ((congrArg Subtype.val
        (Set.projIcc_of_mem (a := (d : ℝ)) (b := (T : ℝ)) hdT hdmem)).symm)
  have hlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  intro j
  apply toLp_of_sq_error μ (fun n => J n j) (G j) (fun n => hJ n j) (hG₂ j)
  intro e he
  let B := ν.real univ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let η := e/(1+B)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηb : B*η^2 ≤ e^2 := by
    have h : B ≤ (1+B)^2 := by nlinarith only [hB,sq_nonneg B]
    have heq' : e = (1+B)*η := by
      dsimp only [η]
      field_simp [show 1+B ≠ 0 by positivity]
    conv_rhs => rw [heq',mul_pow]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  obtain ⟨r,hr,hεr⟩ := hsmall η hη
  filter_upwards [hlim.eventually (gt_mem_nhds hr)] with n hn
  obtain ⟨hc,hi,hρ₀,hm,hs⟩ := hρ n
  have h := hεr (ρ n) (ε n) hn hc hρ₀ hi hm hs j
  have hh : (∫ p, (J n j p-G j p)^2 ∂μ) = ∫ p, (Jd n j p-G j p)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hdom] with p hp
    dsimp only [J,Jd]
    rw [heq p.1 hp]
  exact hh.le.trans (h.2.trans hηb)

end KS.Stability
