import KS.Stability.PhysicalSpace.NormalizedCutoff
import KS.Stability.Estimates.FixedCompactCutoffFourierTime

open Set Filter MeasureTheory
open scoped FourierTransform ContDiff

namespace KS.Stability

/-- All four classical jets used in the cutoff equation are jointly
continuous on the true positive physical set. -/
theorem physicalKS_slope_joint_jet (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (n : ℕ) (hn : n ≤ 4) :
    ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv n
      (physicalKSHeightSlope φ hφ z.1) z.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  have H : ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv (n+1)
      (fun x => globalHeightRepresentativeTime φ hφ z.1 x) z.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    rcases lt_or_eq_of_le hn with h|rfl
    · exact continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ (n+1)
        (by omega)
    · exact (continuousOn_globalHeight_fifthSpatialDerivative φ hφ).1
  have hc : ContinuousOn (fun z : ℝ × ℝ =>
      2*(iteratedDeriv (n+1) (fun x => globalHeightRepresentativeTime φ hφ z.1 x) z.2).re)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn H)
  exact hc.congr fun z hz => congrFun (physicalKSHeightSlope_iteratedDeriv φ hφ hz.1 n hn) z.2

private theorem physicalKS_normalized_jet_formula (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {p s x₀ r τ : ℝ} (ht : 0 < s+r^4*τ)
    (n : ℕ) (hn : n ≤ 4) (x : ℝ) :
    iteratedDeriv n (physicalKSNormalizedVelocity φ hφ p s x₀ r τ) x =
      r^3*r^n*iteratedDeriv n (physicalKSHeightSlope φ hφ (s+r^4*τ))
        (x₀+r*x+p*((s+r^4*τ)-s)) - if n=0 then r^3*p else 0 := by
  let t := s+r^4*τ
  let W := physicalKSHeightSlope φ hφ t
  let a := fun z : ℝ => x₀+z+p*(t-s)
  let V := fun z : ℝ => W (a z)-p
  have hV : ContDiff ℝ 4 V :=
    ((physicalKSHeightSlope_space_contDiff_four φ hφ ht).comp (by show ContDiff ℝ 4 a; dsimp [a]; fun_prop)).sub contDiff_const
  have e : physicalKSNormalizedVelocity φ hφ p s x₀ r τ = fun z => r^3*V (r*z) := by
    rfl
  have hj : ContDiff ℝ n V := hV.of_le (by exact_mod_cast hn)
  have he := congrFun (iteratedDeriv_comp_const_mul hj r) x
  rw [e,iteratedDeriv_const_mul_field (r^3) (fun z => V (r*z)),he]
  by_cases hn₀ : n=0
  · subst n
    simp only [iteratedDeriv_zero,pow_zero,mul_one,ite_true,V,W,a,t]
    ring
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn₀
    have e₁ : V = fun z => -p+W (z+(x₀+p*(t-s))) := by
      funext z
      unfold V a
      rw [show x₀+z+p*(t-s) = z+(x₀+p*(t-s)) by ring]
      ring
    rw [e₁,iteratedDeriv_const_add hpos,iteratedDeriv_comp_add_const,ite_eq_right hn₀,sub_zero]
    change r^3*(r^n*iteratedDeriv n W (r*x+(x₀+p*(t-s)))) = _
    rw [show r*x+(x₀+p*(t-s)) = x₀+r*x+p*(t-s) by ring]
    ring

/-- Continuity of the normalized true spatial jets used by the local
Fourier argument. -/
theorem physicalKS_normalized_jet_joint (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ r : ℝ) (n : ℕ) (hn : n ≤ 4) :
    ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv n
      (physicalKSNormalizedVelocity φ hφ p s x₀ r z.1) z.2)
      {z : ℝ × ℝ | 0 < s+r^4*z.1} := by
  let A := fun z : ℝ × ℝ => (s+r^4*z.1,x₀+r*z.2+p*((s+r^4*z.1)-s))
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hJ := (physicalKS_slope_joint_jet φ hφ n hn).comp hA.continuousOn
    (fun z hz => show A z ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) from ⟨hz,mem_univ _⟩)
  have hc : ContinuousOn (fun z : ℝ × ℝ =>
      r^3*r^n*iteratedDeriv n (physicalKSHeightSlope φ hφ (A z).1) (A z).2 -
        if n=0 then r^3*p else 0) {z : ℝ × ℝ | 0 < s+r^4*z.1} :=
    (continuousOn_const.mul hJ).sub continuousOn_const
  exact hc.congr fun z hz => physicalKS_normalized_jet_formula φ hφ hz n hn z.2

/-- Actual normalized, compactly cut off background. Its time
derivative in each Fourier mode is the transform of the genuine PDE
density. This uses no bound on the uncut solution outside the tube. -/
theorem physicalKS_normalized_cutoff_fourier_derivative (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ r : ℝ)
    {a b l u τ : ℝ} (ht : τ ∈ Ioo a b)
    (hPos : ∀ t ∈ Ioo a b, 0 < s+r^4*t) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    (hZero : ∀ x ∉ Icc l u, χ x = 0) (ξ : ℝ) :
    let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
    let f := fun t x => ((χ x*V t x : ℝ) : ℂ)
    let G := fun t x => ((χ x*(-iteratedDeriv 4 (V t) x -
      r^2*iteratedDeriv 2 (V t) x - V t x*deriv (V t) x) : ℝ) : ℂ)
    HasDerivAt (fun t => 𝓕 (f t) ξ) (𝓕 (G τ) ξ) τ := by
  dsimp only
  let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
  let f := fun t x => ((χ x*V t x : ℝ) : ℂ)
  let G := fun t x => ((χ x*(-iteratedDeriv 4 (V t) x -
    r^2*iteratedDeriv 2 (V t) x - V t x*deriv (V t) x) : ℝ) : ℂ)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
     HasDerivAt (fun t => f t x) (G t x) t := by
    have hv : HasDerivAt (fun t => V t x) (-iteratedDeriv 4 (V t) x -
        r^2*iteratedDeriv 2 (V t) x - V t x*deriv (V t) x) t :=
      hasDerivAt_physicalKSNormalizedVelocity_PDE φ hφ (hPos t ht) x
    exact (hv.const_mul (χ x)).ofReal_comp
  have hc (j : ℕ) (hj : j ≤ 4) : ContinuousOn
      (fun z : ℝ × ℝ => iteratedDeriv j (V z.1) z.2) (Ioo a b ×ˢ (univ : Set ℝ)) :=
    (physicalKS_normalized_jet_joint φ hφ p s x₀ r j hj).mono fun z hz => hPos z.1 hz.1
  have hG : ContinuousOn (Function.uncurry G) (Ioo a b ×ˢ (univ : Set ℝ)) := by
    have hc₀ : ContinuousOn (fun z : ℝ × ℝ => V z.1 z.2) (Ioo a b ×ˢ (univ : Set ℝ)) := by
      simpa only [iteratedDeriv_zero] using hc 0 (by decide)
    have hc₁ : ContinuousOn (fun z : ℝ × ℝ => deriv (V z.1) z.2) (Ioo a b ×ˢ (univ : Set ℝ)) := by
      simpa only [iteratedDeriv_one] using hc 1 (by decide)
    have hχc := (hχ.continuous.comp continuous_snd).continuousOn (s := Ioo a b ×ˢ (univ : Set ℝ))
    change ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) _
    exact Complex.continuous_ofReal.comp_continuousOn
      (hχc.mul (((hc 4 (by decide)).neg.sub (continuousOn_const.mul (hc 2 (by decide)))).sub (hc₀.mul hc₁)))
  exact fourier_hasDerivAt_of_fixed_compact_cutoff (l := l) (r := u) (f := f) ht
    (fun t h => Complex.continuous_ofReal.comp (hχ.continuous.mul
      (physicalKSNormalizedVelocity_space_smooth φ hφ (hPos t h)).continuous))
    (fun t _ x hx => by simp [f,hZero x hx])
    hG hd ξ


end KS.Stability
