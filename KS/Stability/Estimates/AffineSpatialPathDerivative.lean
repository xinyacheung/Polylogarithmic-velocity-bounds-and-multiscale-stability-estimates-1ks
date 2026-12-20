import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter
open scoped Topology

namespace KS.Stability

/-- Differentiate a fixed-speed path using only the actual time
derivative at the receiving coordinate and a continuous spatial
derivative nearby. The argument keeps the whole spatial segment
between the path and the receiving coordinate in the region. -/
theorem hasDerivAt_on_affine_spatial_path {f q : ℝ → ℝ → ℝ} {a s x p g : ℝ}
    (hs : a < s) (hT : HasDerivAt (fun t => f t x) g s)
    (hx : ∀ t > a, ∀ y, HasDerivAt (f t) (q t y) y)
    (hq : ContinuousOn (Function.uncurry q) (Ioi a ×ˢ (univ : Set ℝ))) :
    HasDerivAt (fun t => f t (x+p*(t-s))) (g+p*q s x) s := by
  let c := q s x
  let R := fun t => (f t (x+p*(t-s))-f t x)/(t-s)
  have hc : ContinuousAt (Function.uncurry q) (s,x) :=
    hq.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hs,mem_univ _⟩)
  have hLim : Tendsto R (𝓝[≠] s) (𝓝 (p*c)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    let η := ε/(|p|+1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨r,hr,hqball⟩ := Metric.continuousAt_iff.mp hc η hη
    have hW : 0 < r/(|p|+1) := div_pos hr (by positivity)
    have hball : ∀ᶠ t in 𝓝 s, t ∈ Metric.ball s (r/(|p|+1)) :=
      Metric.ball_mem_nhds s hW
    have hbase : ∀ᶠ t in 𝓝 s, |t-s| < r/(|p|+1) :=
      hball.mono (by intro t ht; simpa only [Metric.mem_ball,Real.dist_eq] using ht)
    have hnear := hbase.filter_mono (nhdsWithin_le_nhds (s := ({s} : Set ℝ)ᶜ))
    have hpos₀ : ∀ᶠ t in 𝓝 s, a < t := Ioi_mem_nhds hs
    have hpos : ∀ᶠ t in 𝓝[≠] s, a < t := hpos₀.filter_mono nhdsWithin_le_nhds
    have hne : ∀ᶠ t in 𝓝[≠] s, t ≠ s := self_mem_nhdsWithin
    filter_upwards [hnear,hpos,hne] with t ht hta hts
    let y := x+p*(t-s)
    have hxr : |t-s| < r := by
      have hh := (lt_div_iff₀ (by positivity : 0 < |p|+1)).mp ht
      nlinarith only [hh,abs_nonneg p,abs_nonneg (t-s),
        mul_nonneg (abs_nonneg p) (abs_nonneg (t-s))]
    have hpr : |y-x| < r := by
      have hh := (lt_div_iff₀ (by positivity : 0 < |p|+1)).mp ht
      rw [show y-x = p*(t-s) by dsimp [y]; ring,abs_mul]
      nlinarith only [hh,abs_nonneg (t-s)]
    have hSeg (z : ℝ) (hz : z ∈ Icc (min x y) (max x y)) : |z-x| ≤ |y-x| := by
      rcases le_total x y with hxy|hyx
      · rw [min_eq_left hxy,max_eq_right hxy] at hz
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact sub_le_sub_right hz.2 x
      · rw [min_eq_right hyx,max_eq_left hyx] at hz
        rw [abs_of_nonpos (sub_nonpos.mpr hz.2),abs_of_nonpos (sub_nonpos.mpr hyx)]
        linarith only [hz.1]
    have hDif : |(f t y-c*y)-(f t x-c*x)| ≤ η*|y-x| := by
      have Hd (z : ℝ) (_ : z ∈ Icc (min x y) (max x y)) :
          HasDerivWithinAt (fun w => f t w-c*w) (q t z-c)
            (Icc (min x y) (max x y)) z :=
        by simpa only [id, mul_one] using ((hx t hta z).fun_sub ((hasDerivAt_id z).const_mul c)).hasDerivWithinAt
      have Hb (z : ℝ) (hz : z ∈ Icc (min x y) (max x y)) : ‖q t z-c‖ ≤ η := by
        have hBall : dist (t,z) (s,x) < r := by
          rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
          exact max_lt hxr ((hSeg z hz).trans_lt hpr)
        have he : ‖q t z-c‖ < η := by
          simpa only [Function.uncurry,Real.dist_eq,Real.norm_eq_abs,c] using hqball hBall
        exact he.le
      simpa only [Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le Hd Hb (convex_Icc _ _)
          (show x ∈ Icc (min x y) (max x y) from ⟨min_le_left _ _,le_max_left _ _⟩)
          (show y ∈ Icc (min x y) (max x y) from ⟨min_le_right _ _,le_max_right _ _⟩)
    have hd : t-s ≠ 0 := sub_ne_zero.mpr hts
    rw [Real.dist_eq]
    change |(f t y-f t x)/(t-s)-p*c| < ε
    rw [show (f t y-f t x)/(t-s)-p*c = ((f t y-c*y)-(f t x-c*x))/(t-s) by
      dsimp [y]; field_simp [hd]; ring]
    rw [abs_div]
    apply (div_lt_iff₀ (abs_pos.mpr hd)).2
    have hδ : η*|p| < ε := by
      dsimp [η]
      have h := (div_lt_iff₀ (show 0 < |p|+1 by positivity)).mpr
        (show ε*|p| < ε*(|p|+1) by linarith)
      simpa only [div_mul_eq_mul_div] using h
    rw [show y-x = p*(t-s) by dsimp [y]; ring,abs_mul] at hDif
    exact hDif.trans_lt (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hδ (abs_pos.mpr hd))
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (hT.tendsto_slope.add hLim).congr'
  filter_upwards [show ∀ᶠ t in 𝓝[≠] s, t ≠ s from self_mem_nhdsWithin] with t ht
  simp only [slope_fun_def_field,sub_self,mul_zero,add_zero,R]
  ring


end KS.Stability
