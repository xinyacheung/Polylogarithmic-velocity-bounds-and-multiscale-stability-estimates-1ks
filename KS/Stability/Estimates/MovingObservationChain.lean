import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Asymptotics
open scoped Topology

namespace KS.Stability

/-- Differentiate a spatial observation along a straight moving frame.
Only the spatial derivative must be jointly continuous near the point. -/
theorem hasDerivAt_straight_moving_observation
    {F Q : ℝ → ℝ → ℝ} {a b t x p d : ℝ}
    (ht : t ∈ Ioo a b)
    (hTime : HasDerivAt (fun τ => F τ x) d t)
    (hSpace : ∀ τ ∈ Ioo a b, ∀ y, HasDerivAt (F τ) (Q τ y) y)
    (hQ : ContinuousAt (fun z : ℝ × ℝ => Q z.1 z.2) (t,x)) :
    HasDerivAt (fun τ => F τ (x+p*(τ-t))) (d+p*Q t x) t := by
  apply HasDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let c := ε/(2*(1+|p|))
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨δ,hδ,hClose⟩ := Metric.continuousAt_iff.mp hQ c hc
  have hn : ∀ᶠ τ in 𝓝 t, τ ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  have hNear : ∀ᶠ τ in 𝓝 t, τ ∈ Metric.ball t (δ/(1+|p|)) :=
    Metric.ball_mem_nhds _ (div_pos hδ (by positivity))
  have hTime' := (Asymptotics.isLittleO_iff.mp hTime.isLittleO) (by linarith : 0 < ε/2)
  filter_upwards [hn,hNear,hTime'] with τ hτ hnear htime
  let h := p*(τ-t)
  let g : ℝ → ℝ := fun u => F τ (x+u*h)-u*h*Q t x
  have hd (u : ℝ) :
      HasDerivAt g ((Q τ (x+u*h)-Q t x)*h) u := by
    have hu : HasDerivAt (fun v : ℝ => x+v*h) h u := by
      simpa only [id_eq,one_mul] using (((hasDerivAt_id u).mul_const h).const_add x)
    have H := ((hSpace τ hτ (x+u*h)).comp u hu).fun_sub
      (((hasDerivAt_id u).mul_const h).mul_const (Q t x))
    convert H using 1
    · funext v
      dsimp [g,Function.comp_def]
    · ring
  have hδa : |τ-t| < δ/(1+|p|) := by simpa only [Metric.mem_ball,Real.dist_eq] using hnear
  have hδb := (lt_div_iff₀ (by positivity : 0 < 1+|p|)).mp hδa
  have hS (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) : ‖(Q τ (x+u*h)-Q t x)*h‖ ≤ c*|h| := by
    have hProduct : dist (τ,x+u*h) (t,x) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul]
      have hR : |h| = |p| * |τ-t| := abs_mul _ _
      rw [hR,abs_of_nonneg hu.1]
      have H := mul_le_mul_of_nonneg_right hu.2.le (show 0 ≤ |p| * |τ-t| by positivity)
      constructor <;> nlinarith only [H,hδb,abs_nonneg p,abs_nonneg (τ-t),
        mul_nonneg (abs_nonneg p) (abs_nonneg (τ-t))]
    have hD := le_of_lt (hClose hProduct)
    rw [Real.dist_eq] at hD
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right hD (abs_nonneg _)
  have hg := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g)
    (fun u _ => (hd u).hasDerivWithinAt) hS
  have hg' : |F τ (x+h)-F τ x-h*Q t x| ≤ c*|h| := by
    rw [Real.norm_eq_abs] at hg
    convert hg using 1
    congr 1
    dsimp only [g]
    ring
  have hcost : c*|h| ≤ (ε/2)*|τ-t| := by
    rw [show |h| = |p| * |τ-t| from abs_mul _ _,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    dsimp [c]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2*(1+|p|))).2
    nlinarith only [hε]
  simp only [smul_eq_mul,Real.norm_eq_abs] at htime
  simp only [smul_eq_mul,Real.norm_eq_abs,sub_self,mul_zero,add_zero]
  calc
    _ = |(F τ (x+h)-F τ x-h*Q t x)+(F τ x-F t x-(τ-t)*d)| := by
      congr 1
      dsimp [h]
      ring
    _ ≤ |F τ (x+h)-F τ x-h*Q t x|+|F τ x-F t x-(τ-t)*d| := abs_add_le _ _
    _ ≤ _ := by linarith only [hg'.trans hcost,htime]


end KS.Stability
