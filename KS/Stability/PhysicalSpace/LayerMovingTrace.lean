import KS.Stability.Estimates.MovingTraceEnergy
import KS.Stability.PhysicalSpace.LayerCutoffTrace
import KS.Stability.PhysicalSpace.LayerWeakJetCoefficients
import KS.Stability.PhysicalSpace.LinearizedHeightElapsedRestriction

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators

namespace KS.Stability

set_option maxHeartbeats 1300000 in
/-- Continuity of the weighted unmollified trace through elapsed time zero on
a window starting at positive physical time. The trajectory needs only C(H¹). -/
theorem physicalLayer_trace_time_continuous {k : ℕ} (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P : C(TimeInterval T,H1)) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) :
    Continuous (fun t : TimeInterval T => ∫ x,
      (Real.exp (-(∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) ((s : ℝ)+t) x)) *
        (h1Representative (P t) x).re)^2/2) := by
  let τ := fun t : TimeInterval T => (s : ℝ)+(t : ℝ)
  let b := fun (t : TimeInterval T) x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) (τ t) x
  let c := fun t x => Real.exp (-b t x)^2/2
  have hac : (s : ℝ) ≤ s+(T : ℝ) := le_add_of_nonneg_right T.property
  have ht (t : TimeInterval T) : τ t ∈ Icc (s : ℝ) (s+(T : ℝ)) :=
    ⟨le_add_of_nonneg_right t.property.1,add_le_add (le_refl _) t.property.2⟩
  have hm (t : TimeInterval T) : Measurable (c t) := by
    have hb := (physicalKSLayerWeight_spatial φ₀ hφ h θ hh ((show 0 < (s : ℝ) from hs).trans_le (ht t).1)).1
    exact ((Real.continuous_exp.measurable.comp hb.continuous.measurable.neg).pow_const 2).div_const 2
  have hcap (t : TimeInterval T) (x : ℝ) : |c t x| ≤ 1/2 := by
    change |Real.exp (-b t x)^2/2| ≤ _
    rw [abs_of_nonneg (by positivity)]
    have hb : 0 ≤ b t x :=
      physicalKSLayerWeight_nonneg φ₀ hφ h θ hh hθ ((show 0 < (s : ℝ) from hs).trans_le (ht t).1) x
    have hexp : Real.exp (-b t x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)
    have H := pow_le_pow_left₀ (Real.exp_nonneg _) hexp 2
    exact div_le_div_of_nonneg_right (H.trans_eq (one_pow 2)) (by norm_num)
  have hc (x : ℝ) : Continuous (fun t => c t x) := by
    have hτ : Continuous τ := continuous_const.add continuous_subtype_val
    have hb : Continuous (fun t => b t x) := by
      apply continuous_finsetSum
      intro j _
      obtain ⟨J,hJ⟩ := physicalKSHeightGap_uniform_time_lipschitz φ₀ hφ (hh j) hs hac
      exact continuous_const.mul ((hJ x).continuousOn.comp_continuous hτ ht)
    exact ((Real.continuous_exp.comp hb.neg).pow 2).div_const 2
  let R := Complex.reCLM.compLpL 2 (volume : Measure ℝ)
  let f : C(TimeInterval T,Lp ℝ 2 (volume : Measure ℝ)) :=
    ⟨fun t => R (h1ToL2 (P t)), R.continuous.comp (h1ToL2.continuous.comp P.continuous)⟩
  let A := ContinuousLinearMap.mul ℝ ℝ
  let M := A.holderL (volume : Measure ℝ) 2 2 1
  let F : C(TimeInterval T,Lp ℝ 1 (volume : Measure ℝ)) :=
    ⟨fun t => M (f t) (f t), M.continuous₂.comp (f.continuous.prodMk f.continuous)⟩
  have H := moving_integral volume c (1/2) hm hcap hc F
  convert H using 1
  funext t
  apply integral_congr_ae
  filter_upwards [A.coeFn_holder (r := 1) (f t) (f t),Complex.reCLM.coeFn_compLpL (p := 2)
    (h1ToL2 (P t)), h1Representative_ae (P t)] with x hx hfx hrep
  change F t x = f t x * f t x at hx
  change f t x = (h1ToL2 (P t) x).re at hfx
  rw [hx,hfx,hrep]
  dsimp only [c,b,τ]
  ring


/-- Window restriction preserves the common pressure and every layer
of the signed material potential. -/
theorem physicalLayerWeakJetCoefficients_eq_on_overlap {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    {a b c d t : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (ht : t ∈ Icc a b) (ht' : t ∈ Icc c d) (x : ℝ) :
    let F := physicalLayerWeakJetCoefficients φ hφ h θ hab
    let G := physicalLayerWeakJetCoefficients φ hφ h θ hcd
    F.1 (t,x) = G.1 (t,x) ∧ F.2.1 (t,x) = G.2.1 (t,x) ∧
      F.2.2.1 (t,x) = G.2.2.1 (t,x) ∧ F.2.2.2 (t,x) = G.2.2.2 (t,x) := by
  have H (j : Fin k) := physicalWeakJetCoefficients_eq_on_overlap φ hφ hab hcd ht ht' (h j) (θ j) x
  have Hq := (physicalWeakJetCoefficients_eq_on_overlap φ hφ hab hcd ht ht' 1 0 x).2.2.2
  dsimp only [physicalLayerWeakJetCoefficients]
  refine ⟨Finset.sum_congr rfl fun j _ => (H j).1,
    Finset.sum_congr rfl fun j _ => (H j).2.1,
    Finset.sum_congr rfl fun j _ => (H j).2.2.1,?_⟩
  rw [Hq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [(H j).2.2.2]

end KS.Stability
