import KS.Stability.PhysicalSpace.LayerBaseRate

open Set MeasureTheory
open scoped NNReal
namespace KS.Stability

theorem real_mass (a : H1) (ha : star (h1ToL2 a) = h1ToL2 a) :
    (∫ x, ((h1Representative a x).re)^2/2) = ‖h1ToL2 a‖^2/2 := by
  rw [l2_norm_sq_eq_integral,integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards [h1Representative_ae a,(star_eq_self_iff_ae_im_eq_zero _).mp ha] with x hx hi
  rw [hx,Complex.sq_norm,Complex.normSq_apply,hi]
  ring

theorem finite_window_physical_mass (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) : ∃ C : ℝ, ∀ (a : H1) (P : C(TimeInterval T,H1)),
    IsPhysicalLinearizedHeight φ hφ s T a P → ∀ t, ‖h1ToL2 (P t)‖ ≤ C*‖h1ToL2 a‖ := by
  obtain ⟨K,hK⟩ := physicalKSHeightSlope_uniform_lipschitz φ hφ (t₀ := (s : ℝ))
    (t₁ := (s : ℝ)+(T : ℝ)) hs (le_add_of_nonneg_right T.property)
  let L : ℝ := 17/2+(K : ℝ)
  refine ⟨Real.exp (L*T/2),?_⟩
  intro a P hP t
  let v : Fin 0 → ℝ := Fin.elim0
  have H := hP.layer_energy_bounded_pressure_base φ hφ s T hs a P t v v v v
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) 0 (K : ℝ)
    (by norm_num) (fun u hu x => by
      simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := x)
        (hK u ⟨hu.1,hu.2.trans (add_le_add_right t.property.2 _)⟩))
    (fun _ _ j => j.elim0) (fun _ _ j => j.elim0)
  simp only [Finset.univ_eq_empty,Finset.sum_empty,neg_zero,Real.exp_zero,one_mul,
    zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at H
  rw [real_mass _ (hP.2.1 t),real_mass _ (hP.2.1 _),hP.1] at H
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have he : Real.exp ((2*(4+1/4:ℝ)+(K:ℝ))*t) ≤ Real.exp (L*T/2)^2 := by
    rw [sq,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ = L*(t : ℝ) := by dsimp [L]; ring
      _ ≤ L*(T : ℝ) := mul_le_mul_of_nonneg_left t.property.2 hL
      _ = _ := by ring
  have h := mul_le_mul_of_nonneg_left he (sq_nonneg ‖h1ToL2 a‖)
  nlinarith [norm_nonneg (h1ToL2 (P t)), mul_nonneg (Real.exp_pos (L*T/2)).le (norm_nonneg (h1ToL2 a))]

end KS.Stability