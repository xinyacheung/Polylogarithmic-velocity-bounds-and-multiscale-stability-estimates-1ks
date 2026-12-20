import KS.Stability.Reverse.JointLocalPhysicalJoint
import KS.Stability.PhysicalSpace.ActualNormalizedModalRestart
import KS.Stability.Estimates.TruncatedSpatialJets

open MeasureTheory Set Filter
open scoped FourierTransform ContDiff BigOperators Topology

namespace KS.Stability

/-- The spatial Duhamel formula for the real KS cutoff from an actual
protected interval, with the terminal kernel still at positive age.
The derivative of the earlier actual cutoff trace needs only a
finite qualitative bound on its own compact support. -/
theorem reverse_joint_local_spatial_restart (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ r : ℝ)
    {t₀ a b t₁ δ : ℝ} (ht₀ : t₀ < a) (ha : a ≤ b-δ) (ht₁ : b < t₁)
    (hPos : ∀ t ∈ Ioo t₀ t₁, 0 < s+r^4*t)
    (hδ : 0 < δ) (hb : b-a ≤ 1) (hr : r^2 ∈ Icc (0 : ℝ) 1)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 6 χ)
    (hZero : ∀ x ∉ Icc (-2 : ℝ) 2, χ x = 0)
    (hχ₀ : ∀ x, |χ x| ≤ 1)
    (hVA : ∀ y ∈ Icc (-2 : ℝ) 2, |physicalKSNormalizedVelocity φ hφ p s x₀ r a y| ≤ 1)
    (j : ℕ) (hj : j ≤ 6) (x : ℝ) :
    let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
    let f := fun t x => ((χ x*V t x : ℝ) : ℂ)
    let G := fun i t x => (realLocalCutoffSource (r^2) χ (V t) i x : ℂ)
    (∫ y, 𝓕⁻ (localQuarticMultiplier 0 (r^2) δ) (x-y)*iteratedDeriv j (f (b-δ)) y) =
      (∫ y, 𝓕⁻ (localQuarticMultiplier j (r^2) (b-a)) (x-y)*f a y)+
        ∑ i : Fin 4, ∫ t in a..(b-δ),∫ y,
          𝓕⁻ (localQuarticMultiplier (j+i.val) (r^2) (b-t)) (x-y)*G i t y := by
  dsimp only
  let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
  let f := fun t x => ((χ x*V t x : ℝ) : ℂ)
  let G := fun i t x => (realLocalCutoffSource (r^2) χ (V t) i x : ℂ)
  let g := iteratedDeriv j (f (b-δ))
  have hI (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Ioo t₀ t₁ :=
    ⟨ht₀.trans_le ht.1,ht.2.trans_lt ht₁⟩
  have haB : a ≤ b := ha.trans (sub_le_self _ hδ.le)
  have htA : a ∈ Icc a b := ⟨le_rfl,haB⟩
  have htB : b-δ ∈ Icc a b := ⟨ha,sub_le_self _ hδ.le⟩
  have hF (t : ℝ) (ht : t ∈ Icc a b) : ContDiff ℝ 6 (f t) :=
    Complex.ofRealCLM.contDiff.comp (hχ.mul (reverse_joint_local_normalized_smooth (φ:=φ) (hφ:=hφ) (hPos t (hI t ht))))
  have hFZ (t : ℝ) (y : ℝ) (hy : y ∉ Icc (-2 : ℝ) 2) : f t y = 0 := by
    simp [f,hZero y hy]
  have hFI (t : ℝ) (ht : t ∈ Icc a b) (n : ℕ) (hn : n ≤ 6) :
      Integrable (iteratedDeriv n (f t)) :=
    integrable_iteratedDeriv_of_fixed_compact_cutoff (hF t ht) (hFZ t) hn
  have hUInt : Integrable (f a) := by simpa only [iteratedDeriv_zero, Function.uncurry, V] using hFI a htA 0 (by decide)
  have hUB (y : ℝ) : ‖f a y‖ ≤ 1 := by
    by_cases hy : y ∈ Icc (-2 : ℝ) 2
    · change ‖((χ y*V a y : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (hχ₀ y) (hVA y hy) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · rw [hFZ a y hy,norm_zero]
      exact zero_le_one
  have hgc : Continuous g := (hF _ htB).continuous_iteratedDeriv j (by exact_mod_cast hj)
  have hgZ (y : ℝ) (hy : y ∉ Icc (-2 : ℝ) 2) : g y = 0 := by
    have H₀ : ∀ᶠ z in 𝓝 y, z ∈ (Icc (-2 : ℝ) 2)ᶜ := isClosed_Icc.isOpen_compl.mem_nhds hy
    have H : f (b-δ) =ᶠ[𝓝 y] fun _ : ℝ => (0 : ℂ) := H₀.mono (hFZ (b-δ))
    change iteratedDeriv j (f (b-δ)) y = 0
    rw [H.iteratedDeriv_eq,iteratedDeriv_fun_const_zero]
  have hk : IsCompact (Icc (-2 : ℝ) 2) := isCompact_Icc
  obtain ⟨B,hB⟩ := (hk.image hgc.norm).bddAbove
  have hgB (y : ℝ) : ‖g y‖ ≤ max 0 B := by
    by_cases hy : y ∈ Icc (-2 : ℝ) 2
    · exact (hB (mem_image_of_mem _ hy)).trans (le_max_right _ _)
    · rw [hgZ y hy,norm_zero]
      exact le_max_left _ _
  have hvI : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ (univ : Set ℝ)) := by
    have hSub : Icc a b ×ˢ (univ : Set ℝ) ⊆ {z : ℝ × ℝ | 0 < s+r^4*z.1} :=
      fun z hz => hPos z.1 (hI z.1 hz.1)
    have h := (physicalKS_normalized_jet_joint φ hφ p s x₀ r 0 (by decide)).mono hSub
    refine (show ContinuousOn (fun z : ℝ × ℝ => V z.1 z.2)
      (Icc a b ×ˢ (univ : Set ℝ)) from by simpa only [iteratedDeriv_zero] using h).congr ?_
    intro z _
    rcases z with ⟨t,y⟩
    rfl
  have hGcont (i : Fin 4) : ContinuousOn (Function.uncurry (G i)) (Icc a b ×ˢ (univ : Set ℝ)) := by
    change ContinuousOn (fun z : ℝ × ℝ => G i z.1 z.2) _
    exact Complex.continuous_ofReal.comp_continuousOn
      (realLocalCutoffSource_joint_continuousOn _ χ (hχ.of_le (by norm_num)) hvI i)
  have hGs (i : Fin 4) (t : ℝ) (_ : t ∈ Icc a b) (y : ℝ) (hy : y ∉ Icc (-2 : ℝ) 2) :
      G i t y = 0 := by
    dsimp only [G]
    rw [realLocalCutoffSource_eq_zero_outside _ _ _ hZero i y hy,Complex.ofReal_zero]
  refine localQuartic_truncated_spatial_jets hδ ha hb hr j x (f a) g G
    hUInt (hF a htA).continuous hUB (hFI (b-δ) htB j hj) hgc (max 0 B)
    (le_max_left _ _) hgB hGcont hGs ?_
  intro ξ
  have hmod := physicalKS_normalized_cutoff_modal_restart φ hφ p s x₀ r
    ht₀ ha ((sub_le_self _ hδ.le).trans_lt ht₁) hPos χ (hχ.of_le (by norm_num)) hZero ξ
  have he : 𝓕 g ξ = ((((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)^j)*𝓕 (f (b-δ)) ξ := by
    have H := congrFun (Real.fourier_iteratedDeriv (N := (6 : ℕ∞)) (n := j) (hF (b-δ) htB)
      (fun k hk => hFI (b-δ) htB k (by exact_mod_cast hk)) (by exact_mod_cast hj)) ξ
    change 𝓕 (iteratedDeriv j (f (b-δ))) ξ = _
    rw [H]
    simp only [smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    congr 2
    ring
  have he₀ : localQuarticMultiplier 0 (r^2) δ ξ * 𝓕 g ξ =
      localQuarticMultiplier j (r^2) δ ξ * 𝓕 (f (b-δ)) ξ := by
    rw [he]
    simp only [localQuarticMultiplier,pow_zero,one_mul]
    ring
  rw [he₀]
  exact localQuartic_truncated_modal_jets (r^2) a b δ ξ j
    (fun t => 𝓕 (f t) ξ) (fun i t => 𝓕 (G i t) ξ) hmod


end KS.Stability
