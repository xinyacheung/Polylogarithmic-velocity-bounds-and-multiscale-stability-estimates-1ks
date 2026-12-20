import KS.Stability.Estimates.TruncatedActualKernelSource

open MeasureTheory Set Filter
open scoped FourierTransform BigOperators

namespace KS.Stability

/-- At every auxiliary terminal age d, the four conservative slots
act on their own genuine kernels. This identity only integrates
lags b-t ≥ d, even for the fourth spatial derivative. -/
theorem localQuartic_truncated_spatial_jets
    {ε a b d l r : ℝ} (hd : 0 < d) (hab : a ≤ b-d) (hb : b-a ≤ 1)
    (hε : ε ∈ Icc (0 : ℝ) 1) (j : ℕ) (x : ℝ)
    (u g : ℝ → ℂ) (G : Fin 4 → ℝ → ℝ → ℂ)
    (hu : Integrable u) (hcu : Continuous u) (hBu : ∀ y, ‖u y‖ ≤ 1)
    (hg : Integrable g) (hcg : Continuous g) (B : ℝ) (hB : 0 ≤ B)
    (hBg : ∀ y, ‖g y‖ ≤ B)
    (hG : ∀ i, ContinuousOn (Function.uncurry (G i)) (Icc a b ×ˢ (univ : Set ℝ)))
    (hG0 : ∀ i t, t ∈ Icc a b → ∀ y ∉ Icc l r, G i t y = 0)
    (hModal : ∀ ξ, localQuarticMultiplier 0 ε d ξ*𝓕 g ξ =
      localQuarticMultiplier j ε (b-a) ξ*𝓕 u ξ+
        ∫ t in a..(b-d),∑ i : Fin 4, localQuarticMultiplier (j+i.val) ε (b-t) ξ*𝓕 (G i t) ξ) :
    (∫ y, 𝓕⁻ (localQuarticMultiplier 0 ε d) (x-y)*g y) =
      (∫ y, 𝓕⁻ (localQuarticMultiplier j ε (b-a)) (x-y)*u y)+
        ∑ i : Fin 4, ∫ t in a..(b-d),∫ y,
          𝓕⁻ (localQuarticMultiplier (j+i.val) ε (b-t)) (x-y)*G i t y := by
  let L := fun ξ => localQuarticMultiplier 0 ε d ξ*𝓕 g ξ
  let R := fun ξ => localQuarticMultiplier j ε (b-a) ξ*𝓕 u ξ
  let H := fun i : Fin 4 => fun t ξ => localQuarticMultiplier (j+i.val) ε (b-t) ξ*𝓕 (G i t) ξ
  let J := fun i ξ => ∫ t in a..(b-d), H i t ξ
  have hb₀ : b-a ∈ Ioc (0 : ℝ) 1 := ⟨by linarith,hb⟩
  have hd₀ : d ∈ Ioc (0 : ℝ) 1 := ⟨hd,by linarith⟩
  have hI (i : Fin 4) : Integrable (Function.uncurry (H i)) ((volume.restrict (Ioc a (b-d))).prod volume) :=
    localQuartic_compact_source_positive_age_integrable hε hd hb (j+i.val) (hG i) (hG0 i)
  have hIJ (i : Fin 4) : Integrable (J i) := by
    simpa only [J,intervalIntegral.integral_of_le hab,Function.uncurry] using (hI i).integral_prod_right
  have hIR : Integrable R := localQuartic_integrable_symbol_fourier hε hb₀ j hu
  have hIS : Integrable (∑ i : Fin 4,J i) := integrable_finsetSum' _ (fun i _ => hIJ i)
  have hic (i : Fin 4) (ξ : ℝ) : ContinuousOn (fun t => H i t ξ) (Icc a (b-d)) := by
    have hc₁ : Continuous (fun t : ℝ => localQuarticMultiplier (j+i.val) ε (b-t) ξ) := by
      unfold localQuarticMultiplier
      fun_prop
    have hc₂ := fourier_continuousOn_of_fixed_compact_cutoff (hG i) (hG0 i) ξ
    exact hc₁.continuousOn.mul (hc₂.mono (Icc_subset_Icc_right (sub_le_self _ hd.le)))
  have he : L = (fun ξ => R ξ+(∑ i : Fin 4,J i) ξ) := by
    funext ξ
    rw [Finset.sum_apply]
    have hF (i : Fin 4) : IntervalIntegrable (fun t => H i t ξ) volume a (b-d) :=
      (hic i ξ).intervalIntegrable_of_Icc hab
    exact (hModal ξ).trans (congrArg (R ξ+·) (intervalIntegral.integral_finsetSum (fun i _ => hF i)))
  have h_inv (i : Fin 4) := localQuartic_compact_source_inverse hd hab hb hε (j+i.val) x (G i) (hG i) (hG0 i)
  have hsum : 𝓕⁻ (∑ i : Fin 4,J i) x = ∑ i : Fin 4, 𝓕⁻ (J i) x := by
    classical
    have haux (I : Finset (Fin 4)) : 𝓕⁻ (∑ i ∈ I,J i) x = ∑ i ∈ I,𝓕⁻ (J i) x := by
      induction I using Finset.induction_on with
      | empty => simp only [Finset.sum_empty,Real.fourierInv_eq',Pi.zero_apply,smul_zero,integral_zero]
      | insert i I hi hInd =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi]
        change 𝓕⁻ (fun ξ => J i ξ+(∑ k ∈ I,J k) ξ) x = _
        rw [inverseFourier_add_of_L1 (hIJ i) (integrable_finsetSum' _ (fun k _ => hIJ k)),hInd]
    exact haux Finset.univ
  calc
    _ = 𝓕⁻ L x := (localQuartic_fourier_inversion_pointwise 0 hε hd₀ g hg hcg B hB hBg x).symm
    _ = 𝓕⁻ R x + ∑ i : Fin 4,𝓕⁻ (J i) x := by
      rw [he,inverseFourier_add_of_L1 hIR hIS,hsum]
    _ = _ := by
      rw [localQuartic_fourier_inversion_pointwise j hε hb₀ u hu hcu 1 zero_le_one hBu x]
      congr 1
      exact Finset.sum_congr rfl fun i _ => h_inv i


end KS.Stability
