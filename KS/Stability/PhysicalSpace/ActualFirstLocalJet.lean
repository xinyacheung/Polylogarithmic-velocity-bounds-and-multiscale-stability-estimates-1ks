import KS.Stability.PhysicalSpace.ActualFirstLocalSourceRates
import KS.Stability.PhysicalSpace.ActualNormalizedSpatialRestart
import KS.Stability.Estimates.CompactJetTerminal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Filter MeasureTheory
open scoped FourierTransform ContDiff Topology BigOperators

namespace KS.Stability

theorem localQuartic_integrated_first_source_bound {a b d C : ℝ} (hd : 0 < d)
    (ha : a ≤ b-d) (hb : b-a = 1) (hC : 0 ≤ C) (f : ℝ → ℂ)
    (hF : ∀ t ∈ Ioc a (b-d), ‖f t‖ ≤ C*(1+(b-t)^(-1/2 : ℝ))) :
    ‖∫ t in a..(b-d), f t‖ ≤ 3*C := by
  let G := fun t => C*(1+(b-t)^(-1/2 : ℝ))
  have hi : IntervalIntegrable (fun t : ℝ => (b-t)^(-1/2 : ℝ)) volume a (b-d) := by
    simpa only [sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := b-a) (b := b-(b-d))
        (by norm_num : (-1 : ℝ) < -1/2)).comp_sub_left b
  have hGi : IntervalIntegrable G volume a (b-d) :=
    (intervalIntegrable_const.add hi).const_mul C
  have H := intervalIntegral.norm_integral_le_of_norm_le ha
    (Eventually.of_forall hF) hGi
  apply H.trans
  rw [show (∫ t in a..(b-d), G t) = C*((b-d-a)+ ∫ t in a..(b-d),(b-t)^(-1/2 : ℝ)) by
    rw [show G = (fun t => C*(1+(b-t)^(-1/2 : ℝ))) from rfl,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const hi,intervalIntegral.integral_const,
      smul_eq_mul,mul_one],
    intervalIntegral.integral_comp_sub_left (f := fun t => t^(-1/2 : ℝ)) b,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1/2)),
    show b-(b-d) = d by ring,hb]
  have hD : 0 ≤ d^(1/2 : ℝ) := Real.rpow_nonneg hd.le _
  rw [show (-1/2 : ℝ)+1 = 1/2 by norm_num]
  simp only [Real.one_rpow]
  apply (mul_le_mul_of_nonneg_left (show b-d-a + (1-d^(1/2 : ℝ))/(1/2) ≤ 3 by linarith) hC).trans_eq
  ring

/-- At the center of the true normalized past cylinder, a one-unit
local velocity cap gives the first spatial derivative bound. No
estimate on the background outside the spatial support is needed. -/
theorem physicalKS_first_normalized_jet_of_actual_local_past
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    (hone : ∀ x ∈ Ioo (-1 : ℝ) 1, χ x = 1)
    (hzero : ∀ x ∉ Icc (-2 : ℝ) 2, χ x = 0)
    (hχ₀ : ∀ x, |χ x| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ r : ℝ)
      {t₀ a b t₁ : ℝ}, t₀ < a → b < t₁ → (∀ t ∈ Ioo t₀ t₁, 0 < s+r^4*t) →
      b-a = 1 → r^2 ∈ Icc (0 : ℝ) 1 →
      (∀ t ∈ Icc a b, ∀ y ∈ Icc (-2 : ℝ) 2,
        |physicalKSNormalizedVelocity φ hφ p s x₀ r t y| ≤ 1) →
      ∀ x ∈ Icc (-(1/2) : ℝ) (1/2 : ℝ),
      |deriv (physicalKSNormalizedVelocity φ hφ p s x₀ r b) x| ≤ C := by
  obtain ⟨C₀,hC₀,H₀⟩ := localQuartic_bounded_convolution 1
  obtain ⟨C₁,hC₁,H₁⟩ := localQuartic_first_source_rates χ hχ hone hzero hχ₀
  refine ⟨C₀+12*C₁,by positivity,?_⟩
  intro φ hφ p s x₀ r t₀ a b t₁ ht₀ ht₁ hPos hb hr hAmp x hx
  have hab : a < b := by linarith
  let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
  let f := fun t x => ((χ x*V t x : ℝ) : ℂ)
  let g := fun t => iteratedDeriv 1 (f t)
  let G := fun i t x => (realLocalCutoffSource (r^2) χ (V t) i x : ℂ)
  have hI (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Ioo t₀ t₁ :=
    ⟨ht₀.trans_le ht.1,ht.2.trans_lt ht₁⟩
  have hV (t : ℝ) (ht : t ∈ Icc a b) : Continuous (V t) :=
    (physicalKSNormalizedVelocity_space_smooth φ hφ (hPos t (hI t ht))).continuous
  have hfcont : Continuous (f a) :=
    Complex.continuous_ofReal.comp (hχ.continuous.mul (hV a ⟨le_rfl,hab.le⟩))
  have hfb (y : ℝ) : ‖f a y‖ ≤ 1 := by
    by_cases hy : y ∈ Icc (-2 : ℝ) 2
    · change ‖((χ y*V a y : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (hχ₀ y) (hAmp a ⟨le_rfl,hab.le⟩ y hy) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · simp [f,hzero y hy]
  have hK₀ : ‖∫ y, 𝓕⁻ (localQuarticMultiplier 1 (r^2) (b-a)) (x-y)*f a y‖ ≤ C₀ := by
    have H := (H₀ (r^2) hr (b-a) (by rw [hb]; exact ⟨zero_lt_one,le_rfl⟩)
      (f a) 1 zero_le_one hfcont.aestronglyMeasurable (Eventually.of_forall hfb) x).2
    simpa only [hb,mul_one,Real.one_rpow] using H
  let S := {z : ℝ × ℝ | 0 < s+r^4*z.1}
  have hD (t y : ℝ) (ht : (t,y) ∈ S) :
      g t y = ((deriv χ y*V t y+χ y*deriv (V t) y : ℝ) : ℂ) := by
    have hV₄ : ContDiff ℝ 4 (V t) := physicalKSNormalizedVelocity_space_smooth φ hφ ht
    have hW : ContDiff ℝ 1 (χ*V t) := (hχ.mul hV₄).of_le (by norm_num)
    have E := congrFun (iteratedDeriv_comp_coeReal (χ*V t) 1 hW) y
    simpa only [g,f,iteratedDeriv_one,deriv_mul (hχ.differentiable (by norm_num)).differentiableAt
      (hV₄.differentiable (by norm_num)).differentiableAt,Pi.mul_apply] using E
  have hcV : ContinuousOn (fun z : ℝ × ℝ => V z.1 z.2) S := by
    simpa only [iteratedDeriv_zero] using physicalKS_normalized_jet_joint φ hφ p s x₀ r 0 (by decide)
  have hcD : ContinuousOn (fun z : ℝ × ℝ => deriv (V z.1) z.2) S := by
    simpa only [iteratedDeriv_one] using physicalKS_normalized_jet_joint φ hφ p s x₀ r 1 (by decide)
  have hcG : ContinuousOn (Function.uncurry g) S := by
    have hχd := ((hχ.deriv' : ContDiff ℝ 3 (deriv χ)).continuous.comp continuous_snd).continuousOn (s := S)
    have hχv := (hχ.continuous.comp continuous_snd).continuousOn (s := S)
    exact (Complex.continuous_ofReal.comp_continuousOn ((hχd.mul hcV).add (hχv.mul hcD))).congr
      (fun z hz => hD z.1 z.2 hz)
  have hS : IsOpen S := by dsimp [S]; exact isOpen_lt continuous_const (by fun_prop)
  have hTip : ContinuousAt (Function.uncurry g) (b,x) :=
    hcG.continuousAt (hS.mem_nhds (hPos b (hI b ⟨hab.le,le_rfl⟩)))
  have hgZ (t : ℝ) (_ : t ∈ Icc a b) (y : ℝ) (hy : y ∉ Icc (-2 : ℝ) 2) : g t y = 0 := by
    have H₀ : ∀ᶠ z in 𝓝 y, z ∈ (Icc (-2 : ℝ) 2)ᶜ := isClosed_Icc.isOpen_compl.mem_nhds hy
    have H : f t =ᶠ[𝓝 y] fun _ : ℝ => (0 : ℂ) := H₀.mono fun z hz => by simp [f,hzero z hz]
    change iteratedDeriv 1 (f t) y = 0
    rw [H.iteratedDeriv_eq,iteratedDeriv_fun_const_zero]
  have hlim := localQuartic_compact_jet_terminal_trace hr hab g x
    (hcG.mono fun z hz => hPos z.1 (hI z.1 hz.1)) hTip hgZ
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 := by
    have h : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 := Iio_mem_nhds zero_lt_one
    exact h.filter_mono nhdsWithin_le_nhds
  have hdpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have H := le_of_tendsto hlim.norm (show ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖∫ y, 𝓕⁻ (localQuarticMultiplier 0 (r^2) δ) (x-y)*g (b-δ) y‖ ≤ C₀+12*C₁ from by
    filter_upwards [hsmall,hdpos] with δ hd₁ hd
    have ha : a ≤ b-δ := by linarith
    have E := physicalKS_normalized_cutoff_spatial_restart φ hφ p s x₀ r ht₀ ha ht₁ hPos
      hd hb.le hr χ hχ hzero hχ₀ (hAmp a ⟨le_rfl,hab.le⟩) 1 (by decide) x
    change (∫ y, 𝓕⁻ (localQuarticMultiplier 0 (r^2) δ) (x-y)*g (b-δ) y) = _ at E
    rw [E]
    refine (norm_add_le _ _).trans (add_le_add hK₀ ?_)
    apply (norm_sum_le _ _).trans
    have hQ (i : Fin 4) : ‖∫ t in a..(b-δ),∫ y,
        𝓕⁻ (localQuarticMultiplier (1+i.val) (r^2) (b-t)) (x-y)*G i t y‖ ≤ 3*C₁ := by
      apply localQuartic_integrated_first_source_bound hd ha hb hC₁
      intro t ht
      have htB : t ∈ Icc a b := ⟨ht.1.le,ht.2.trans (sub_le_self _ hd.le)⟩
      exact H₁ (r^2) hr (b-t) ⟨by have hh := ht.2; linarith,by linarith [ht.1]⟩
        (V t) (hV t htB) (hAmp t htB) x hx i
    exact (Finset.sum_le_sum (fun i _ => hQ i)).trans_eq (by simp; ring))
  have hnear : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hNχ : ∀ᶠ y in 𝓝 x, y ∈ Ioo (-1 : ℝ) 1 := Ioo_mem_nhds hnear.1 hnear.2
  have heχ : χ =ᶠ[𝓝 x] fun _ : ℝ => 1 := hNχ.mono hone
  have hxχ : deriv χ x = 0 := by rw [heχ.deriv_eq,deriv_const]
  rw [hD b x (hPos b (hI b ⟨hab.le,le_rfl⟩)),hxχ,hone x hnear,zero_mul,zero_add,one_mul,
    Complex.norm_real,Real.norm_eq_abs] at H
  exact H


end KS.Stability
