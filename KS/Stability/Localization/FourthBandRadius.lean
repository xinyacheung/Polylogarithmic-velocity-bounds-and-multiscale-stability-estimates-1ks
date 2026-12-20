import KS.Stability.Localization.PhysicalFourthCompactness
open Set MeasureTheory SchwartzMap Filter
namespace KS.Stability
/-- Uniform fixed radius from the natural square-root translation rate.
It suffices for the supplied cost only to control allowed positive shifts. -/
theorem local_fourth_band_radius (M ε : ℝ) (hm : 0≤M) (hp : 0<ε) :
    ∃ l : ℝ,0<l ∧ 2*l<1/2 ∧ ∀ h∈Icc l (2*l),|h|≤1/8 ∧ M*Real.sqrt |h|≤ε^4/2 := by
  let d := ε^4/(2*(M+1))
  have dp : 0<d := by dsimp [d]; positivity
  let l := min (1/16) (d^2/2)
  have pl : 0<l := lt_min (by norm_num) (by positivity)
  have l1 : l≤1/16 := min_le_left ..
  have l2 : l≤d^2/2 := min_le_right ..
  refine ⟨l,pl,by linarith,?_⟩
  intro h hh
  rw [abs_of_pos (pl.trans_le hh.1)]
  refine ⟨by linarith only [hh.2,l1],?_⟩
  have H := Real.sqrt_le_sqrt (show h≤d^2 by linarith only [hh.2,l2])
  rw [Real.sqrt_sq dp.le] at H
  have price : (M+1)*d=ε^4/2 := by dsimp [d]; field_simp [show M+1≠0 by linarith]
  exact (mul_le_mul_of_nonneg_left H hm).trans ((mul_le_mul_of_nonneg_right (by linarith : M≤M+1) dp.le).trans_eq price)
/-- Positive fourth increment mass on the half-box is bounded by the
full-box estimate. Continuity of the true slices supplies both integrals. -/
theorem local_fourth_core_bound (u : ℝ→ℝ→ℝ) (a b h : ℝ) (ab : a≤b)
    (cu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (cv : ContinuousOn (Function.uncurry (fun t x => u t (x+h))) (Icc a b ×ˢ Icc (-1:ℝ) 1)) :
    (∫ t in a..b,∫ x in (-(1/2):ℝ)..1/2,(u t (x+h)-u t x)^4)≤
    ∫ t in a..b,∫ x in (-1:ℝ)..1,(u t (x+h)-u t x)^4 := by
  let f := fun t x => (u t (x+h)-u t x)^4
  have cf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc (-1:ℝ) 1) := by
    apply ((cv.sub cu).pow 4).congr; rintro ⟨t,x⟩ _; rfl
  have lr : (-1:ℝ)≤1 := by norm_num
  have core : Icc (-(1/2):ℝ) (1/2)⊆Icc (-1:ℝ) 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  apply intervalIntegral.integral_mono_on (μ:=volume) ab
    (local_box_time_integrable ab (by norm_num) f (cf.mono (prod_mono (Subset.rfl) core)))
    (local_box_time_integrable ab lr f cf)
  intro t ht
  exact intervalIntegral.integral_mono_interval (μ:=volume) (f:=f t) (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall fun x => by dsimp [f]; positivity) ((finite_HL_rectangle_integrals ab lr f cf).2.2.1 t ht)
end KS.Stability
