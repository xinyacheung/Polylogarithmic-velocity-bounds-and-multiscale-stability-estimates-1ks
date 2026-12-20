import KS.Stability.Estimates.MovingObservationChain
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter Asymptotics
open scoped Topology

namespace KS.Stability

/-- On a protected rectangle, uniform spatial Lipschitz control of the
actual slope gives joint continuity of that slope. This is the
qualification needed to change the frame in a material derivative. -/
theorem continuousAt_buffered_spatial_slope
    {F D : ℝ → ℝ → ℝ} {a b c d t x K : ℝ} (hK : 0 ≤ K)
    (ht : t ∈ Ioo a b) (hx : x ∈ Ioo c d)
    (hF : Continuous (Function.uncurry F))
    (hD : ∀ s ∈ Ioo a b, ∀ y ∈ Ioo c d, HasDerivAt (F s) (D s y) y)
    (hL : ∀ s ∈ Ioo a b, ∀ y ∈ Ioo c d, ∀ z ∈ Ioo c d, |D s y-D s z| ≤ K*|y-z|) :
    ContinuousAt (Function.uncurry D) (t,x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let h := min ((d-x)/2) (ε/(4*(K+1)))
  have hp : 0 < h := lt_min (by linarith only [hx.2]) (by positivity)
  have hc : x < d-h := by have H := min_le_left ((d-x)/2) (ε/(4*(K+1))); linarith only [H,hx.2]
  have hKh : K*h ≤ ε/4 := by
    have H := (le_div_iff₀ (by positivity : 0 < 4*(K+1))).mp
      (min_le_right ((d-x)/2) (ε/(4*(K+1))))
    nlinarith only [H,hp]
  let R := fun z : ℝ × ℝ => (F z.1 (z.2+h)-F z.1 z.2)/h
  have hR : Continuous R :=
    ((hF.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hF).div_const _
  have hApprox (z : ℝ × ℝ) (hz : z ∈ Ioo a b ×ˢ Ioo c (d-h)) :
      |D z.1 z.2-R z| ≤ K*h := by
    have hpos : z.2 < z.2+h := by linarith only [hp]
    have hInto (y : ℝ) (hy : y ∈ Icc z.2 (z.2+h)) : y ∈ Ioo c d :=
      ⟨hz.2.1.trans_le hy.1,by linarith only [hz.2.2,hy.2]⟩
    have hFs : Continuous (F z.1) :=
      hF.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope (f := F z.1) hpos hFs.continuousOn
      (fun y hy => (hD z.1 hz.1 y (hInto y ⟨hy.1.le,hy.2.le⟩)).differentiableAt.differentiableWithinAt)
    have hY := hD z.1 hz.1 y (hInto y ⟨hy.1.le,hy.2.le⟩)
    rw [hY.deriv,show z.2+h-z.2=h by ring] at he
    change D z.1 y=R z at he
    rw [←he]
    have H := hL z.1 hz.1 z.2 (hInto _ ⟨le_rfl,hpos.le⟩) y (hInto _ ⟨hy.1.le,hy.2.le⟩)
    rw [abs_sub_comm z.2 y,abs_of_nonneg (sub_nonneg.mpr hy.1.le)] at H
    exact H.trans (mul_le_mul_of_nonneg_left (by linarith only [hy.2]) hK)
  have hN : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,x), z ∈ Ioo a b ×ˢ Ioo c (d-h) :=
    prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (Ioo_mem_nhds hx.1 hc)
  have hR' : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,x), dist (R z) (R (t,x)) < ε/4 :=
    Metric.tendsto_nhds.mp hR.continuousAt (ε/4) (by linarith only [hε])
  filter_upwards [hN,hR'] with z hz hz'
  have H := hApprox z hz
  have H₀ := hApprox (t,x) ⟨ht,⟨hx.1,hc⟩⟩
  rw [Real.dist_eq] at hz' ⊢
  change |D z.1 z.2-D t x| < ε
  calc
    _ = |(D z.1 z.2-R z)+(R z-R (t,x))+(R (t,x)-D t x)| := by congr 1; ring
    _ ≤ |D z.1 z.2-R z|+|R z-R (t,x)|+|R (t,x)-D t x| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by
      rw [abs_sub_comm (R (t,x)) (D t x)]
      linarith only [H,H₀,hKh,hz',hε]


end KS.Stability
