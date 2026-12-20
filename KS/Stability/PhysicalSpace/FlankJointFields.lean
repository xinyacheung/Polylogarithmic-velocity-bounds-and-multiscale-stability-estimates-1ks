import KS.Stability.PhysicalSpace.FlankTimeRegularity
import KS.Stability.PhysicalSpace.FlankLocalBounds
import KS.Stability.PhysicalSpace.LinearizedHeightCenteredContinuity

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- On one true closed positive rectangle the actual flank itself,
its spatial jets, and its conserved temporal derivative are joint
continuous fields. The compact input band is chosen from the kernel. -/
theorem physicalFlank_joint_fields_on_rect (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : r ≠ 0)
    {a c l u : ℝ} (ha : 0 < a) (hac : a ≤ c) (hlu : l ≤ u) :
    let V := fun t x => physicalKSFlankSample φ hφ
      (centeredLinearizedHeightKernel (physicalFlankKernel r hr) x) t
    let D := Icc a c ×ˢ Icc l u
    (∀ n : ℕ, ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv n (V p.1) p.2) D) ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => V s p.2) p.1) D := by
  dsimp only
  let ρ := physicalFlankKernel r hr
  let V := fun t x => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ x) t
  let U := physicalKSHeightSlope φ hφ
  let D := Icc a c ×ˢ Icc l u
  let T := fun p : ℝ × ℝ => ((projIcc a c hac p.1 : ℝ),p.2)
  have hcT : Continuous T :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have htD (p : ℝ × ℝ) : T p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
    ⟨ha.trans_le (projIcc a c hac p.1).property.1,mem_univ _⟩
  have he (t : ℝ) (ht : t ∈ Icc a c) (y : ℝ) : T (t,y) = (t,y) := by
    dsimp only [T]
    rw [projIcc_of_mem hac ht]
  have hU : ContinuousOn (Function.uncurry U) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ 1 (by norm_num)))
  let G := fun p => Function.uncurry U (T p)
  have hG : Continuous G := hU.comp_continuous hcT htD
  have hband (g : ℝ → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) (j : ℕ) :
      ContinuousOn (fun p : ℝ × ℝ => ∫ y, g (p.2-y)*(U p.1 y)^j) D := by
    have H := (continuousOn_centered_integral_on_band (fun p => (G p)^j)
      (hG.pow j) g hg hgc hlu).mono (show D ⊆ (univ : Set ℝ) ×ˢ Icc l u
        from fun p hp => ⟨mem_univ _,hp.2⟩)
    apply H.congr
    intro p hp
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    dsimp only [G,Function.uncurry]
    change g (p.2-y)*(U p.1 y)^j = g (p.2-y)*(Function.uncurry U (T (p.1,y)))^j
    rw [he p.1 hp.1]
    rfl
  have hI (n : ℕ) : HasCompactSupport (iteratedDeriv n (ρ : ℝ → ℂ)) := by
    induction n with
    | zero => rw [iteratedDeriv_zero]; exact (physicalFlankKernel_spec r hr).1
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hκ (n : ℕ) : HasCompactSupport (schwartzDerivative n ρ : ℝ → ℂ) := by
    rw [schwartzDerivative_coe]
    exact hI n
  have hReal (f : ℝ → ℂ) (hf : HasCompactSupport f) :
      HasCompactSupport (fun x => (f x).re) := by
    obtain ⟨K,hK,hz⟩ := exists_compact_iff_hasCompactSupport.mpr hf
    exact exists_compact_iff_hasCompactSupport.mp ⟨K,hK,fun x hx => by rw [hz x hx,Complex.zero_re]⟩
  constructor
  · intro n
    have H := hband (fun x => (schwartzDerivative n ρ x).re)
      (Complex.continuous_re.comp (schwartzDerivative n ρ).continuous)
      (hReal _ (hκ n)) 1
    apply H.congr
    intro p hp
    change iteratedDeriv n (V p.1) p.2 = _
    rw [(physicalKSFlankSample_spatial_jets φ hφ ρ (physicalFlankKernel_spec r hr).1
      (ha.trans_le hp.1.1) n).2]
    change (∫ y, (centeredLinearizedHeightKernel (schwartzDerivative n ρ) p.2 y).re*U p.1 y) = _
    simp_rw [centeredLinearizedHeightKernel_apply,pow_one]
  · let f := fun y => -(iteratedDeriv 4 (ρ : ℝ → ℂ) y)-iteratedDeriv 2 (ρ : ℝ → ℂ) y
    have hf' : HasCompactSupport f := by
      change HasCompactSupport (-(iteratedDeriv 4 (ρ : ℝ → ℂ))-iteratedDeriv 2 (ρ : ℝ → ℂ))
      exact (hI 4).neg.sub (hI 2)
    have hfc : Continuous f :=
      ((ρ.smooth 4).continuous_iteratedDeriv 4 (by norm_num)).neg.sub
        ((ρ.smooth 2).continuous_iteratedDeriv 2 (by norm_num))
    have hD : Continuous (deriv (ρ : ℝ → ℂ)) := (ρ.smooth 1).continuous_deriv (by norm_num)
    have H := (hband (fun y => (f y).re) (Complex.continuous_re.comp hfc)
      (hReal f hf') 1).sub
        ((hband (fun y => (deriv (ρ : ℝ → ℂ) y).re) (Complex.continuous_re.comp hD)
          (hReal _ (physicalFlankKernel_spec r hr).1.deriv) 2).div_const 2)
    apply H.congr
    intro p hp
    have J := (physicalKSFlankSample_centered_time_deriv φ hφ ρ p.2 (ha.trans_le hp.1.1)).deriv
    change deriv (fun s => V s p.2) p.1 =
      (∫ y, (f (p.2-y)).re*U p.1 y^1) -
      (∫ y, (deriv (ρ : ℝ → ℂ) (p.2-y)).re*(U p.1 y)^2)/2
    simpa only [pow_one] using J


end KS.Stability
