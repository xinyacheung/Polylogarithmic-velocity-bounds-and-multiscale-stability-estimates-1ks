import KS.Stability.Localization.CutoffFourierSpace
import KS.Stability.Estimates.FixedCompactCutoffFourierTime

open MeasureTheory Set
open scoped FourierTransform ContDiff BigOperators

namespace KS.Stability

/-- Conservative forcing in the Fourier representation, with a
left trace and the same finite cut-off support in the past. This is
the modal identity behind the localized derivative estimate. -/
theorem localQuartic_compact_cutoff_modal_restart
    {a b d e l r ε : ℝ} (hab : a ≤ b) (ha : d < a) (hb : b < e)
    (f f' : ℝ → ℝ → ℂ) (G : Fin 4 → ℝ → ℝ → ℂ)
    (hF : ∀ t ∈ Ioo d e, ContDiff ℝ 4 (f t))
    (hCompact : ∀ t ∈ Ioo d e, ∀ x ∉ Icc l r, f t x = 0)
    (hFd : ContinuousOn (Function.uncurry f') (Ioo d e ×ˢ (univ : Set ℝ)))
    (hTime : ∀ t ∈ Ioo d e, ∀ x, HasDerivAt (fun v => f v x) (f' t x) t)
    (hInt : ∀ t ∈ Icc a b, ∀ n ≤ 4, Integrable (iteratedDeriv n (f t)))
    (hG : ∀ t ∈ Icc a b, ∀ j : Fin 4, ContDiff ℝ (j.val : ℕ∞ω) (G j t))
    (hGi : ∀ t ∈ Icc a b, ∀ (j : Fin 4) (m : ℕ), m ≤ j.val → Integrable (iteratedDeriv m (G j t)))
    (hGc : ∀ (j : Fin 4) (ξ : ℝ), ContinuousOn (fun t => 𝓕 (G j t) ξ) (Icc a b))
    (hPDE : ∀ t ∈ Icc a b,
      f' t = (fun x => -iteratedDeriv 4 (f t) x) +
        (fun x => -(ε : ℂ)*iteratedDeriv 2 (f t) x) +
          ∑ j : Fin 4,iteratedDeriv j.val (G j t))
    (ξ : ℝ) :
    𝓕 (f b) ξ = localQuarticMultiplier 0 ε (b-a) ξ*𝓕 (f a) ξ +
      ∫ s in a..b, ∑ j : Fin 4,localQuarticMultiplier j.val ε (b-s) ξ*𝓕 (G j s) ξ := by
  let ν := (2*Real.pi*ξ)^4-ε*(2*Real.pi*ξ)^2
  let S := fun t => ∑ j : Fin 4, ((((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)^j.val)*𝓕 (G j t) ξ
  have ht₀ (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Ioo d e := ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hD (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun t => 𝓕 (f t) ξ) (-(ν : ℂ)*𝓕 (f t) ξ+S t) t := by
    have H := fourier_hasDerivAt_of_fixed_compact_cutoff (ht₀ t ht)
      (fun r hr => (hF r hr).continuous) hCompact hFd hTime ξ
    have hEq := localQuartic_fourier_spatial_operator ε (f t) (fun j => G j t) ξ
      (hF t (ht₀ t ht)) (hInt t ht) (hG t ht) (hGi t ht)
    rw [hPDE t ht,hEq] at H
    exact H
  have hc : ContinuousOn (fun t => 𝓕 (f t) ξ) (Icc a b) :=
    fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hC : ContinuousOn S (Icc a b) := by
    exact continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul (hGc j ξ))
  have D := complex_modal_Duhamel hab (fun t => 𝓕 (f t) ξ) S hc hC
    (fun t ht => hD t ⟨ht.1.le,ht.2.le⟩)
  have hexp (t : ℝ) : Real.exp (-ν*(b-t)) =
      Real.exp (-(b-t)*((2*Real.pi*ξ)^4-ε*(2*Real.pi*ξ)^2)) := by
    congr 1
    dsimp [ν]
    ring
  rw [D]
  congr 1
  · simp only [localQuarticMultiplier,pow_zero,one_mul,hexp]
  · apply intervalIntegral.integral_congr
    intro t _
    simp only [S,localQuarticMultiplier,hexp,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring


end KS.Stability
