import KS.Stability.Reverse.JointLocalSpatialRestart
import KS.Stability.Reverse.JointLocalCutoffJoint
import KS.Stability.Reverse.JointLocalFluxRate
import KS.Stability.PhysicalSpace.ActualFirstLocalJet
import KS.Stability.PhysicalSpace.ActualCutoffJetTrace
import KS.Stability.Localization.CutoffFluxRate
import KS.Stability.Localization.CutoffShellBudget

open Set Filter MeasureTheory
open scoped FourierTransform ContDiff Topology BigOperators

namespace KS.Stability

/-- One step of the real local jet bootstrap. The already controlled
jets are used only inside the protected past box and only for the
nonlinear flux. -/
theorem reverse_joint_local_jet_step
    (n : ℕ) (hn : n ≤ 5) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 6 χ)
    (hone : ∀ x ∈ Ioo (-1 : ℝ) 1, χ x = 1)
    (hzero : ∀ x ∉ Icc (-2 : ℝ) 2, χ x = 0)
    (hχ₀ : ∀ x, |χ x| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ r : ℝ)
      {t₀ a b t₁ : ℝ}, t₀ < a → b < t₁ → (∀ t ∈ Ioo t₀ t₁, 0 < s+r^4*t) →
      b-a = 1 → r^2 ∈ Icc (0 : ℝ) 1 →
      let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
      (∀ t ∈ Icc a b, ∀ y ∈ Icc (-2 : ℝ) 2, |V t y| ≤ 1) →
      ∀ B ≥ (0 : ℝ), (∀ t ∈ Icc a b, ∀ y ∈ Icc (-2 : ℝ) 2,
        ∀ j ≤ n, |iteratedDeriv j (V t) y| ≤ B) →
      ∀ x ∈ Icc (-(1/2) : ℝ) (1/2 : ℝ),
      |iteratedDeriv (n+1) (V b) x| ≤ C*(1+B^2) := by
  let j := n+1
  have hj : j ≤ 6 := by dsimp [j]; omega
  obtain ⟨C₀,hC₀,H₀⟩ := localQuartic_bounded_convolution j
  obtain ⟨C₁,hC₁,H₁⟩ := localQuartic_source_rates_of_nonlinear_flux j χ (hχ.of_le (by norm_num)) hone hzero hχ₀
  obtain ⟨C₂,hC₂,H₂⟩ := reverse_joint_local_flux_rate n hn χ hχ hzero hχ₀
  refine ⟨C₀+12*(C₁+C₂),by positivity,?_⟩
  intro φ hφ p s x₀ r t₀ a b t₁ ht₀ ht₁ hPos hb hr
  dsimp only
  intro hAmp B hB hVB x hx
  have hab : a < b := by linarith
  let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
  let f := fun t x => ((χ x*V t x : ℝ) : ℂ)
  let g := fun t => iteratedDeriv j (f t)
  let G := fun i t x => (realLocalCutoffSource (r^2) χ (V t) i x : ℂ)
  have hI (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Ioo t₀ t₁ :=
    ⟨ht₀.trans_le ht.1,ht.2.trans_lt ht₁⟩
  have hV (t : ℝ) (ht : t ∈ Icc a b) : ContDiff ℝ 6 (V t) :=
    reverse_joint_local_normalized_smooth (φ:=φ) (hφ:=hφ) (hPos t (hI t ht))
  have hfcont : Continuous (f a) :=
    Complex.continuous_ofReal.comp (hχ.continuous.mul (hV a ⟨le_rfl,hab.le⟩).continuous)
  have hfb (y : ℝ) : ‖f a y‖ ≤ 1 := by
    by_cases hy : y ∈ Icc (-2 : ℝ) 2
    · change ‖((χ y*V a y : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (hχ₀ y) (hAmp a ⟨le_rfl,hab.le⟩ y hy) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · simp [f,hzero y hy]
  have hK₀ : ‖∫ y, 𝓕⁻ (localQuarticMultiplier j (r^2) (b-a)) (x-y)*f a y‖ ≤ C₀ := by
    have H := (H₀ (r^2) hr (b-a) (by rw [hb]; exact ⟨zero_lt_one,le_rfl⟩)
      (f a) 1 zero_le_one hfcont.aestronglyMeasurable (Eventually.of_forall hfb) x).2
    simpa only [hb,mul_one,Real.one_rpow] using H
  let S := {z : ℝ × ℝ | 0 < s+r^4*z.1}
  have hcG : ContinuousOn (Function.uncurry g) S := by
    apply (reverse_joint_local_cutoff_joint φ hφ p s x₀ r χ hχ j hj).congr
    rintro ⟨t,y⟩ _
    rfl
  have hS : IsOpen S := by dsimp [S]; exact isOpen_lt continuous_const (by fun_prop)
  have hTip : ContinuousAt (Function.uncurry g) (b,x) :=
    hcG.continuousAt (hS.mem_nhds (hPos b (hI b ⟨hab.le,le_rfl⟩)))
  have hgZ (t : ℝ) (_ : t ∈ Icc a b) (y : ℝ) (hy : y ∉ Icc (-2 : ℝ) 2) : g t y = 0 := by
    have H₀ : ∀ᶠ z in 𝓝 y, z ∈ (Icc (-2 : ℝ) 2)ᶜ := isClosed_Icc.isOpen_compl.mem_nhds hy
    have H : f t =ᶠ[𝓝 y] fun _ : ℝ => (0 : ℂ) := H₀.mono fun z hz => by simp [f,hzero z hz]
    change iteratedDeriv j (f t) y = 0
    rw [H.iteratedDeriv_eq,iteratedDeriv_fun_const_zero]
  have hSub : Icc a b ×ˢ (univ : Set ℝ) ⊆ S := fun z hz => hPos z.1 (hI z.1 hz.1)
  have hlim := localQuartic_compact_jet_terminal_trace hr hab g x (hcG.mono hSub) hTip hgZ
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 := by
    have h : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 := Iio_mem_nhds zero_lt_one
    exact h.filter_mono nhdsWithin_le_nhds
  have hdpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  let C₃ := C₁+C₂*B^2
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  have H := le_of_tendsto hlim.norm (show ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖∫ y, 𝓕⁻ (localQuarticMultiplier 0 (r^2) δ) (x-y)*g (b-δ) y‖ ≤ C₀+12*C₃ from by
    filter_upwards [hsmall,hdpos] with δ hd₁ hd
    have ha : a ≤ b-δ := by linarith
    have E := reverse_joint_local_spatial_restart φ hφ p s x₀ r ht₀ ha ht₁ hPos
      hd hb.le hr χ hχ hzero hχ₀ (hAmp a ⟨le_rfl,hab.le⟩) j hj x
    change (∫ y, 𝓕⁻ (localQuarticMultiplier 0 (r^2) δ) (x-y)*g (b-δ) y) = _ at E
    rw [E]
    refine (norm_add_le _ _).trans (add_le_add hK₀ ?_)
    apply (norm_sum_le _ _).trans
    have hQ (i : Fin 4) : ‖∫ t in a..(b-δ),∫ y,
        𝓕⁻ (localQuarticMultiplier (j+i.val) (r^2) (b-t)) (x-y)*G i t y‖ ≤ 3*C₃ := by
      apply localQuartic_integrated_first_source_bound hd ha hb hC₃
      intro t ht
      have htB : t ∈ Icc a b := ⟨ht.1.le,ht.2.trans (sub_le_self _ hd.le)⟩
      have hLag : b-t ∈ Ioc (0 : ℝ) 1 := ⟨by have hh := ht.2; linarith,by linarith [ht.1]⟩
      have hF := H₂ (r^2) hr (b-t) hLag (V t) (hV t htB) (hAmp t htB) B hB (hVB t htB) x
      rw [show 2+n = j+1 by dsimp [j]; omega] at hF
      have hS := H₁ (r^2) hr (b-t) hLag (V t) (hV t htB).continuous (hAmp t htB) x hx
        (C₂*B^2) (by positivity) hF i
      have hR : 0 ≤ (b-t)^(-1/2 : ℝ) := Real.rpow_nonneg hLag.1.le _
      refine hS.trans ?_
      dsimp [C₃]
      nlinarith only [mul_nonneg hC₁ hR,mul_nonneg hC₂ (sq_nonneg B)]
    exact (Finset.sum_le_sum (fun i _ => hQ i)).trans_eq (by simp; ring))
  have hnear : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hInner := reverse_joint_local_cutoff_inner φ hφ p s x₀ r b x χ hone hnear hj
    (hPos b (hI b ⟨hab.le,le_rfl⟩))
  change g b x = _ at hInner
  rw [hInner,Complex.norm_real,Real.norm_eq_abs] at H
  exact H.trans (by dsimp [C₃]; nlinarith only [hC₂,mul_nonneg hC₀ (sq_nonneg B),mul_nonneg hC₁ (sq_nonneg B)])


end KS.Stability
