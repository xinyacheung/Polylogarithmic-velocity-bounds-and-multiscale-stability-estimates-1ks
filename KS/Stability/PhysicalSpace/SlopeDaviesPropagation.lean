import KS.Stability.PhysicalSpace.SlopeTrueMass
import KS.Stability.Clamped.DaviesGronwall

open MeasureTheory Set SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- True conservative L² propagation from the original rough trace in a
bounded exponential receiver weight, with a single amplitude cap. -/
theorem slope_davies_propagation (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (f : realL2Space) (t : TimeInterval T)
    (m o k : ℝ) (hm : |m|=1) (hk : 1 ≤ k)
    (hcap : ∀ r ∈ Icc (s:ℝ) ((s:ℝ)+t.val), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3) :
    let ψ := fun x => (Real.sqrt (daviesWeight m o x) : ℂ)
    let W := weightMul ψ (davies_sqrt_weight m o).1
    ‖W (slopeU φ hφ s T f t)‖ ≤ Real.exp (29*k^4*t.val)*‖W f.val‖ := by
  intro ψ W
  let z := slopeU φ hφ s T f
  let τ := projIcc 0 T.val T.property
  let E := fun v : ℝ => ‖W (z (τ v))‖^2
  have hc : Continuous E := ((W.continuous.comp (z.continuous.comp continuous_projIcc)).norm).pow 2
  have hreal := ((conservative_operator φ hφ s T).choose_spec f).1
  have he (v : ℝ) : (∫ x, daviesWeight m o x*((z (τ v) x).re)^2) = E v :=
    (davies_energy_norm m o _ (hreal (τ v))).symm
  have H := davies_gronwall_from_trace E hc t.property.1 (show 0 ≤ 58*k^4 by positivity) (by
    intro l hl r hr
    let a : TimeInterval T := ⟨l,hl.1.le,hl.2.trans t.property.2⟩
    let b : TimeInterval T := ⟨r,hl.1.le.trans hr.1,hr.2.trans t.property.2⟩
    have H := slope_true_mass φ hφ s T hs f a b hl.1 hr.1 m o k hm hk
      (fun v hv => hcap v ⟨(le_add_of_nonneg_right a.property.1).trans hv.1,hv.2.trans (add_le_add_right hr.2 _)⟩)
    change (∫ x, daviesWeight m o x*((z (τ r) x).re)^2)-
      (∫ x, daviesWeight m o x*((z (τ l) x).re)^2) ≤
      58*k^4*(∫ v in l..r, ∫ x, daviesWeight m o x*((z (τ v) x).re)^2) at H
    simpa only [he] using H)
  have hz : z = slopeMap T (shiftedKSHeightSlope φ hφ s T) f.val z :=
    (((conservative_operator φ hφ s T).choose_spec f).2 z).mpr rfl
  have h0 : z (initialTime T) = f.val :=
    (congrArg (fun Z : Trajectory T => Z (initialTime T)) hz).trans (slope_map_initial ..)
  have hτ : τ t.val = t := projIcc_of_mem T.property t.property
  have hτ₀ : τ 0 = initialTime T := projIcc_of_mem T.property ⟨le_rfl,T.property⟩
  dsimp only [E] at H
  rw [hτ,hτ₀,h0,sub_zero] at H
  have hey : Real.exp (58*k^4*t.val) = Real.exp (29*k^4*t.val)^2 := by
    rw [sq,← Real.exp_add]; congr 1; ring
  rw [hey] at H
  change ‖W (z t)‖ ≤ _
  nlinarith only [H,norm_nonneg (W (z t)),mul_nonneg (Real.exp_pos (29*k^4*t.val)).le (norm_nonneg (W f.val))]

end KS.Stability
