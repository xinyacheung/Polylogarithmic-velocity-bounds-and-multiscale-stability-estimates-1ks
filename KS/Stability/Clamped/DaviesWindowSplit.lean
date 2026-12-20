import KS.Stability.Clamped.DaviesWindow

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- On the very same time-space rectangle the signed weighted residual
splits into its cutoff source and its drift commutator; each can then be
passed through the distinct limits certified for that term. -/
theorem davies_residual_split (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (hr : ∀ x, (ρ x).im = 0)
    (w χ : ℝ → ℝ) (hw : Continuous w) (hχ : ContDiff ℝ 4 χ) (u v : TimeInterval T)
    (huv : (u : ℝ) ≤ v) {l r : ℝ} (_hlr : l ≤ r) (C : ℝ × ℝ → ℝ) (hC : Continuous C) :
    let a := (s : ℝ)+(u : ℝ); let c := (s : ℝ)+(v : ℝ)
    let ti := fun t => Set.projIcc 0 (T : ℝ) T.property (t-s)
    let V := linearizedHeightRegularizedValue φ hφ s T p P (centeredLinearizedHeightKernel ρ)
    let U := physicalKSHeightSlope φ hφ
    let Y := fun t x => χ x*V t x
    let S := fun t x => χ x*(linearizedHeightWeakRHS φ hφ s T P (centeredLinearizedHeightKernel ρ x) (t-s)).re
    let G := fun t x => -iteratedDeriv 4 (Y t) x-iteratedDeriv 2 (Y t) x-U t x*deriv (Y t) x
    let A := fun t => ∫ x in l..r, w x*(χ x*V t x*linearizedHeightCutoffSource χ (V t) (U t) x)
    let B := fun t => ∫ x in l..r, (χ x)^2*(w x*(V ((s : ℝ)+(ti t : ℝ)) x*C (t,x)))
    (∀ t ∈ Icc a c, ∀ x, C (t,x) = centeredLinearizedHeightDriftError ρ (U t) (fun y => (h1D1 (P (ti t)) y).re) x) →
    IntervalIntegrable A volume a c → IntervalIntegrable B volume a c →
      (∫ t in a..c, ∫ x in l..r, w x*Y t x*(S t x-G t x)) = (∫ t in a..c, A t)+(∫ t in a..c, B t) := by
  intro a c ti V U Y S G A B he hi hj
  rw [← intervalIntegral.integral_add hi hj]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (add_le_add_right huv _)] at ht
  have htI : t-s ∈ Icc 0 (T : ℝ) := by
    change (s : ℝ)+u ≤ t ∧ t ≤ (s : ℝ)+v at ht
    exact ⟨by linarith only [ht.1,u.property.1],by linarith only [ht.2,v.property.2]⟩
  have hti : (ti t : ℝ) = t-s := congrArg Subtype.val (Set.projIcc_of_mem (a := 0) (b := (T : ℝ)) T.property htI)
  have heq : (s : ℝ)+(ti t : ℝ) = t := by rw [hti]; ring
  have hV : ContDiff ℝ 4 (V t) := heq ▸ hP.regularizedValue_contDiff_four φ hφ s T p P ρ hc (ti t)
  have hpₜ : 0 < t := by change (s : ℝ)+u ≤ t ∧ _ at ht; linarith only [ht.1,show (0:ℝ)<s from hs,u.property.1]
  have hφ₄ := (globalHeightRepresentativeTime_spatial_and_timePDE φ hφ t hpₜ).1
  have hU : Continuous (U t) := by
    unfold U physicalKSHeightSlope
    exact continuous_const.mul (Complex.continuous_re.comp (hφ₄.continuous_iteratedDeriv 1 (by decide)))
  have hCut : Continuous (linearizedHeightCutoffSource χ (V t) (U t)) := by
    unfold linearizedHeightCutoffSource
    have hc₁ := hχ.continuous_deriv (by decide)
    have hc₂ := hχ.continuous_iteratedDeriv 2 (by decide)
    have hc₃ := hχ.continuous_iteratedDeriv 3 (by decide)
    have hc₄ := hχ.continuous_iteratedDeriv 4 (by decide)
    have hv₁ := hV.continuous_deriv (by decide)
    have hv₂ := hV.continuous_iteratedDeriv 2 (by decide)
    have hv₃ := hV.continuous_iteratedDeriv 3 (by decide)
    fun_prop (disch := assumption)
  let F := fun x => w x*(χ x*V t x*linearizedHeightCutoffSource χ (V t) (U t) x)
  let H := fun x => (χ x)^2*(w x*(V ((s : ℝ)+(ti t : ℝ)) x*C (t,x)))
  have hf : Continuous F := hw.mul ((hχ.continuous.mul hV.continuous).mul hCut)
  have hh : Continuous H := by
    dsimp only [H]; rw [heq]
    exact (hχ.continuous.pow 2).mul (hw.mul (hV.continuous.mul (hC.comp (continuous_const.prodMk continuous_id))))
  change _ = (∫ x in l..r, F x)+(∫ x in l..r, H x)
  rw [← intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  have hx := hP.regularized_cutoff_RHS φ hφ s T hs p P ρ hc hr χ hχ (ti t) x
  dsimp only at hx
  rw [heq,hti] at hx
  change S t x = G t x+(χ x*_+_) at hx
  dsimp only [F,H,Y]
  rw [hx,heq,he t ht x]
  ring

end KS.Stability
