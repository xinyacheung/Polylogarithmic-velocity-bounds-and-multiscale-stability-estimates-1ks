import KS.Stability.PhysicalSpace.ActualFiniteDeepJointPayment
import KS.Stability.Estimates.AmplitudeMaterialBudget
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators
namespace KS.Stability
/-- Both finite-layer scalar premises of the genuine deep curvature
payment hold beyond a single threshold independent of the window. -/
theorem stopped_deep_curvature_budget {a g : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1) :
    ∃ m : ℝ,1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ),
      1≤V₀ → m≤scaleAmplitude V₀ g n →
      (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∑ i,(j i).θ)≤2*(scaleAmplitude V₀ g n)^(-2/3-a) ∧
      (513:ℝ)*2^2*(∑ i,(j i).θ*((j i).L : ℝ)^(2/3:ℝ))^3≤2 := by
  have H := ((tendsto_rpow_neg_atTop (mul_pos ha hg.1)).eventually_lt_const
    (by norm_num : (0:ℝ)<1/2)).and
    ((tendsto_rpow_neg_atTop (mul_pos (by linarith : 0<2/3+a) hg.1)).eventually_lt_const
      (by norm_num : (0:ℝ)<1/2))
  obtain ⟨l,hl⟩ := eventually_atTop.1 (H.and ((tendsto_rpow_neg_atTop ha).eventually_lt_const
    (by norm_num : (0:ℝ)<1/32)))
  let m := max 2 l
  have hm : 1<m := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (le_max_left _ _)
  have hlm : l≤m := le_max_right _ _
  refine ⟨m,hm,?_⟩
  intro V₀ n φ hφ j h0 hn hw hL
  obtain ⟨hΛ,hΘ⟩ := scaleAmplitude_material_sums V₀ g m a h0 hg hm ha n hn
    (by simpa only [neg_mul] using (hl m hlm).1.1.le)
    (by simpa only [neg_mul] using (hl m hlm).1.2.le)
  rw [← Fin.sum_univ_eq_sum_range] at hΛ hΘ
  have hpos := scaleAmplitude_prefix_ge h0 hg hn
  have hwpos (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [hw]
    exact Real.rpow_nonneg ((zero_lt_one.trans hm).le.trans (hpos i.val (Nat.le_of_lt_succ i.isLt))) _
  have bound : (∑ i,(j i).θ*((j i).L : ℝ)^(2/3:ℝ))≤1/16 := by
    calc
      _ ≤ ∑ i : Fin (n+1),(j i).θ*(scaleAmplitude V₀ g i.val)^(2/3:ℝ) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (j i).L.property (hL i) (by norm_num)) (hwpos i))
      _ ≤ _ := by
        simp only [hw]
        linarith only [hΛ,(hl _ (hlm.trans hn)).2]
  constructor
  · simpa only [hw,show (-2/3-a:ℝ)= -(2/3+a) by ring] using hΘ
  · have hc := pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => mul_nonneg (hwpos i)
        (Real.rpow_nonneg (j i).L.property _))) bound 3
    exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤513*2^2)).trans (by norm_num)
end KS.Stability