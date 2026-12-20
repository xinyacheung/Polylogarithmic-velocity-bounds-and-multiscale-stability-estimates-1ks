import KS.Stability.Clamped.StrongInitial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
open Set Filter MeasureTheory Metric
open scoped Topology
namespace KS.Stability

/-- Differentiate the symmetric elliptic energy using weak continuity of
the original path and strong differentiability of its elliptic image. -/
theorem weak_elliptic_chain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : H →L[ℝ] H) (hR : ∀ a b,inner ℝ (R a) b=inner ℝ a (R b)) (w : ℝ → H)
    (t : ℝ) (F : H) (B : ℝ) (_hB : 0 ≤ B) (hb : ∀ r,‖w r‖ ≤ B)
    (hw : ContinuousAt (fun r => inner ℝ (w r) F) t)
    (hD : HasDerivAt (fun r => R (w r)) F t) :
    HasDerivAt (fun r => inner ℝ (w r) (R (w r))) (2*inner ℝ (w t) F) t := by
  let V := fun r => R (w r)
  let J := fun r => inner ℝ (w r) (R (w r))
  have alg (r : ℝ) : slope J t r = inner ℝ (w r+w t) (slope V t r) := by
    rw [slope_def_field,slope_def_module,real_inner_smul_right,inner_sub_right,inner_add_left,inner_add_left]
    have hcross : inner ℝ (w t) (R (w r))=inner ℝ (w r) (R (w t)) :=
      (hR (w t) (w r)).symm.trans (real_inner_comm _ _)
    dsimp only [V,J]; rw [hcross]; ring
  let L := 𝓝[≠] t
  have Hs : Tendsto (slope V t) L (𝓝 F) := hasDerivAt_iff_tendsto_slope.mp hD
  have Hn : Tendsto (fun r => 2*B*‖slope V t r-F‖) L (𝓝 0) := by
    simpa using ((Hs.sub_const F).norm.const_mul (2*B))
  have err (r : ℝ) : ‖inner ℝ (w r+w t) (slope V t r-F)‖ ≤ 2*B*‖slope V t r-F‖ :=
    (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_add_le _ _).trans (by linarith only [hb r,hb t])) (norm_nonneg _))
  have H0 : Tendsto (fun r => inner ℝ (w r+w t) (slope V t r-F)) L (𝓝 0) :=
    squeeze_zero_norm (fun r => err r) Hn
  have weak : Tendsto (fun r => inner ℝ (w r) F) L (𝓝 (inner ℝ (w t) F)) :=
    hw.tendsto.mono_left nhdsWithin_le_nhds
  have Hlim := H0.add (weak.add_const (inner ℝ (w t) F))
  have Hlim' : Tendsto (slope J t) L (𝓝 (2*inner ℝ (w t) F)) := by
    convert Hlim using 1
    · funext r; rw [alg,inner_sub_right,inner_add_left (w r) (w t) F]; ring
    · rw [zero_add,two_mul]
  exact hasDerivAt_iff_tendsto_slope.mpr Hlim'

end KS.Stability
