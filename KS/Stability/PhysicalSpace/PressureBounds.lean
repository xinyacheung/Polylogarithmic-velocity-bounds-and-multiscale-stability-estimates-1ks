import KS.Stability.Estimates.PressureFlux

open Set Filter MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace KS.Stability

/-- All three boundedness inputs to the whole-line pressure calculation hold
at each positive physical time, by the actual W34 tail representatives. -/
theorem physical_pressure_memLp (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    {t : ℝ} (ht : 0 < t) :
    let q := deriv (physicalKSHeightSlope φ hφ t)
    MemLp q ∞ volume ∧ MemLp (deriv q) ∞ volume ∧ MemLp (deriv (deriv q)) ∞ volume := by
  let T : ℝ≥0 := ⟨t,ht.le⟩
  let s : Icc (T : ℝ) (T : ℝ) := ⟨t,le_rfl,le_rfl⟩
  let Φ := globalHeightRestriction T (globalHeight φ hφ)
  let F := fun x => globalHeightRepresentativeTime φ hφ t x
  have hF : ContDiff ℝ 4 F := (globalHeightRepresentativeTime_classical_properties φ hφ).2.1 t ht
  have he : F = (h1Representative (Φ (includeTimeIntervalFrom T T s)) : ℝ → ℂ) :=
    congrArg (fun f : ℝ →ᵇ ℂ => (f : ℝ → ℂ))
      (globalHeightRepresentativeTime_restriction_apply φ hφ T (includeTimeIntervalFrom T T s))
  have htail := (heightRepresentative_spatialDerivatives_on_tail T T ht le_rfl φ Φ
    (globalHeight_schwartzIntegral φ hφ T) s).2
  let J := fun (n : ℕ) x => 2 * (iteratedDeriv n F x).re
  have hd (n : ℕ) (hn : n < 4) : deriv (J n) = J (n+1) := by
    funext x
    have H := (hF.differentiable_iteratedDeriv n (by exact_mod_cast hn) x).hasDerivAt
    exact (hasDerivAt_twiceRe H).deriv.trans (by simp only [J,iteratedDeriv_succ])
  have hb (n : ℕ) (g : ℝ →ᵇ ℂ) (h : ∀ x, iteratedDeriv n F x = g x) :
      MemLp (J n) ∞ volume := by
    have H : J n = fun x => 2*(g x).re := funext fun x => by simp only [J,h]
    rw [H]
    apply memLp_top_of_bound (continuous_const.mul (Complex.continuous_re.comp g.continuous)).aestronglyMeasurable (2*‖g‖)
    apply Eventually.of_forall
    intro x
    change ‖2*(g x).re‖ ≤ 2*‖g‖
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (g.norm_coe_le_norm x)) (by norm_num)
  have hq : deriv (physicalKSHeightSlope φ hφ t) = J 2 := hd 1 (by decide)
  dsimp only
  rw [hq,hd 2 (by decide),hd 3 (by decide)]
  let u := heightSlopeTrajectory T Φ
  let U := mildH2TrajectoryFrom 0 T T ht (h1D1 φ) u
  let V := mildD2H2Trajectory 0 T T ht le_rfl (h1D1 φ) u
  refine ⟨hb 2 (h2Representative1 (U s)) (fun x => ?_),
    hb 3 (h2Representative0 (V s)) (fun x => ?_),
    hb 4 (h2Representative1 (V s)) (fun x => ?_)⟩
  · rw [he]; exact (htail x).2.1
  · rw [he]; exact (htail x).2.2.1
  · rw [he]; exact (htail x).2.2.2


end KS.Stability
