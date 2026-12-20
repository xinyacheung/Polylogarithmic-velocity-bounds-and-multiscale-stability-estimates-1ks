import KS.Stability.PhysicalSpace.ActualCutoffSourceRegularity
import KS.Stability.Localization.QuarticModalRestart

open MeasureTheory Set
open scoped FourierTransform ContDiff BigOperators

namespace KS.Stability

/-- Genuine localized Duhamel formula for the normalized KS solution
in one fixed Galilean frame, with the exact source slots and original
left trace. The cut-off uses only actual local field values. -/
theorem physicalKS_normalized_cutoff_modal_restart (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ r : ℝ)
    {d a b e l u : ℝ} (hd : d < a) (hab : a ≤ b) (he : b < e)
    (hPos : ∀ t ∈ Ioo d e, 0 < s+r^4*t) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    (hZero : ∀ x ∉ Icc l u, χ x = 0) (ξ : ℝ) :
    let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
    let f := fun t x => ((χ x*V t x : ℝ) : ℂ)
    let G := fun j t x => (realLocalCutoffSource (r^2) χ (V t) j x : ℂ)
    𝓕 (f b) ξ = localQuarticMultiplier 0 (r^2) (b-a) ξ*𝓕 (f a) ξ +
      ∫ t in a..b, ∑ j : Fin 4, localQuarticMultiplier j.val (r^2) (b-t) ξ * 𝓕 (G j t) ξ := by
  dsimp only
  let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
  let f := fun t x => ((χ x*V t x : ℝ) : ℂ)
  let f' := fun t x => ((χ x*(-iteratedDeriv 4 (V t) x -
    r^2*iteratedDeriv 2 (V t) x - V t x*deriv (V t) x) : ℝ) : ℂ)
  let G := fun j t x => (realLocalCutoffSource (r^2) χ (V t) j x : ℂ)
  have htI (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Ioo d e := ⟨hd.trans_le ht.1,ht.2.trans_lt he⟩
  have hV (t : ℝ) (ht : t ∈ Ioo d e) : ContDiff ℝ 4 (V t) :=
    physicalKSNormalizedVelocity_space_smooth φ hφ (hPos t ht)
  have hfR (t : ℝ) (ht : t ∈ Ioo d e) : ContDiff ℝ 4 (χ*V t) := hχ.mul (hV t ht)
  have hf (t : ℝ) (ht : t ∈ Ioo d e) : ContDiff ℝ 4 (f t) :=
    Complex.ofRealCLM.contDiff.comp (hfR t ht)
  have hf0 (t : ℝ) (_ : t ∈ Ioo d e) (x : ℝ) (hx : x ∉ Icc l u) : f t x = 0 := by
    simp [f,hZero x hx]
  have hTime (t : ℝ) (ht : t ∈ Ioo d e) (x : ℝ) :
      HasDerivAt (fun z => f z x) (f' t x) t := by
    have H : HasDerivAt (fun z => V z x) (-iteratedDeriv 4 (V t) x-r^2*iteratedDeriv 2 (V t) x-
        V t x*deriv (V t) x) t := hasDerivAt_physicalKSNormalizedVelocity_PDE φ hφ (hPos t ht) x
    exact (H.const_mul (χ x)).ofReal_comp
  have hc (j : ℕ) (hj : j ≤ 4) : ContinuousOn
      (fun z : ℝ × ℝ => iteratedDeriv j (V z.1) z.2) (Ioo d e ×ˢ (univ : Set ℝ)) :=
    (physicalKS_normalized_jet_joint φ hφ p s x₀ r j hj).mono fun z hz => hPos z.1 hz.1
  have hc₀ : ContinuousOn (fun z : ℝ × ℝ => V z.1 z.2) (Ioo d e ×ˢ (univ : Set ℝ)) := by
    simpa only [iteratedDeriv_zero] using hc 0 (by decide)
  have hc₁ : ContinuousOn (fun z : ℝ × ℝ => deriv (V z.1) z.2) (Ioo d e ×ˢ (univ : Set ℝ)) := by
    simpa only [iteratedDeriv_one] using hc 1 (by decide)
  have hFd : ContinuousOn (Function.uncurry f') (Ioo d e ×ˢ (univ : Set ℝ)) := by
    have hχc := (hχ.continuous.comp continuous_snd).continuousOn (s := Ioo d e ×ˢ (univ : Set ℝ))
    change ContinuousOn (fun z : ℝ × ℝ => f' z.1 z.2) _
    exact Complex.continuous_ofReal.comp_continuousOn
      (hχc.mul (((hc 4 (by decide)).neg.sub (continuousOn_const.mul (hc 2 (by decide)))).sub (hc₀.mul hc₁)))
  have hGR (t : ℝ) (ht : t ∈ Icc a b) (j : Fin 4) :
      ContDiff ℝ (j.val : ℕ∞ω) (realLocalCutoffSource (r^2) χ (V t) j) :=
    realLocalCutoffSource_contDiff _ _ _ hχ (hV t (htI t ht)) j
  have hG (t : ℝ) (ht : t ∈ Icc a b) (j : Fin 4) :
      ContDiff ℝ (j.val : ℕ∞ω) (G j t) :=
    Complex.ofRealCLM.contDiff.comp (hGR t ht j)
  have hG0 (j : Fin 4) (t : ℝ) (x : ℝ) (hx : x ∉ Icc l u) : G j t x = 0 := by
    dsimp only [G]
    rw [realLocalCutoffSource_eq_zero_outside _ _ _ hZero j x hx,Complex.ofReal_zero]
  have hvI : ContinuousOn (Function.uncurry V) (Icc a b ×ˢ (univ : Set ℝ)) :=
    hc₀.mono fun z hz => ⟨htI z.1 hz.1,hz.2⟩
  have hGcont (j : Fin 4) : ContinuousOn (Function.uncurry (G j)) (Icc a b ×ˢ (univ : Set ℝ)) := by
    change ContinuousOn (fun z : ℝ × ℝ => G j z.1 z.2) _
    exact Complex.continuous_ofReal.comp_continuousOn
      (realLocalCutoffSource_joint_continuousOn (r^2) χ hχ
        hvI j)
  have hPDE (t : ℝ) (ht : t ∈ Icc a b) :
      f' t = (fun x => -iteratedDeriv 4 (f t) x) +
        (fun x => -((r^2 : ℝ) : ℂ)*iteratedDeriv 2 (f t) x) +
          ∑ j : Fin 4,iteratedDeriv j.val (G j t) := by
    funext x
    have H := physicalKSNormalizedVelocity_four_source_slots φ hφ (p := p) (x₀ := x₀) (hPos t (htI t ht)) χ hχ x
    have e₀ := (hTime t (htI t ht) x).unique H.ofReal_comp
    change f' t x = ↑(-iteratedDeriv 4 (χ*V t) x-r^2*iteratedDeriv 2 (χ*V t) x+
      ∑ j : Fin 4,iteratedDeriv j.val (realLocalCutoffSource (r^2) χ (V t) j) x) at e₀
    rw [e₀]
    simp only [Pi.add_apply,Finset.sum_apply]
    have ej (j : Fin 4) : iteratedDeriv j.val (G j t) x =
        ↑(iteratedDeriv j.val (realLocalCutoffSource (r^2) χ (V t) j) x) :=
      congrFun (iteratedDeriv_comp_coeReal _ j.val (hGR t ht j)) x
    have ef4 : iteratedDeriv 4 (f t) x = ↑(iteratedDeriv 4 (χ*V t) x) :=
      congrFun (iteratedDeriv_comp_coeReal _ 4 (hfR t (htI t ht))) x
    have ef2 : iteratedDeriv 2 (f t) x = ↑(iteratedDeriv 2 (χ*V t) x) :=
      congrFun (iteratedDeriv_comp_coeReal _ 2 ((hfR t (htI t ht)).of_le (by norm_num))) x
    simp_rw [ef4,ef2,ej]
    push_cast
    ring
  exact localQuartic_compact_cutoff_modal_restart (l := l) (r := u) hab hd he f f' G
    hf hf0 hFd hTime
    (fun t ht j hj => integrable_iteratedDeriv_of_fixed_compact_cutoff
      (hf t (htI t ht)) (hf0 t (htI t ht)) hj)
    hG (fun t ht j m hm => integrable_iteratedDeriv_of_fixed_compact_cutoff
      (hG t ht j) (hG0 j t) hm)
    (fun j ξ => fourier_continuousOn_of_fixed_compact_cutoff (hGcont j) (fun t _ => hG0 j t) ξ)
    hPDE ξ


end KS.Stability
