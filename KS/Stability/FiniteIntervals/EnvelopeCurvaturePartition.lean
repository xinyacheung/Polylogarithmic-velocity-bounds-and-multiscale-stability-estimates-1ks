import KS.Stability.FiniteIntervals.DeepSpatialParabola
import KS.Stability.FiniteIntervals.EnvelopeLocalSlope
import KS.Stability.Estimates.GapSpatialPartition

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- The buffered true finite gap has the same a.e. second derivative
partition as the original envelope. Only the slope is extended to
invoke the zero-set lemma; no envelope is replaced. -/
theorem finiteTwoFoot_gap_second_deriv_ae_on_buffer
    {H U : ℝ → ℝ} {a b c d h L : ℝ} {K : NNReal}
    (hab : a ≤ b) (hcd : c ≤ d) (hh : 0 < h) (hL : 0 ≤ L)
    (hH : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |H x-H y| ≤ L*|x-y|)
    (hU : ∀ x, HasDerivAt H (U x) x) (hDU : Differentiable ℝ U) (hUL : LipschitzWith K U)
    (hBuf : Icc c d ⊆ Ioo (a+4*h*L) (b-4*h*L)) :
    let Δ := fun x => H x-twoFootEnvelopeIn H h a b x
    ∀ᵐ x : ℝ, x ∈ Ioo c d →
      deriv (deriv Δ) x = (if 0 < Δ x then deriv U x+1/h else 0) := by
  dsimp only
  let G := fun x => H (projIcc a b hab x)
  let C := twoFootEnvelopeIn H h a b
  let Δ := fun x => H x-C x
  let q := deriv Δ
  let E := Ioo (a+4*h*L) (b-4*h*L)
  have hL' := clipped_height_lipschitz hab hL hH
  obtain ⟨HC,HL⟩ := finiteTwoFoot_local_slope_lipschitz hab hh hL hH
    (fun x _ => hU x)
    (fun x _ y _ => by simpa only [Real.dist_eq] using hUL.dist_le_mul x y)
  have hq (x : ℝ) (hx : x ∈ E) : q x=U x-deriv C x :=
    ((hU x).fun_sub (HC x hx).1.hasDerivAt).deriv
  let K' : NNReal := ⟨(K : ℝ)+max (K : ℝ) h⁻¹,by positivity⟩
  have hql : LipschitzOnWith K' q (Icc c d) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq,hq x (hBuf hx),hq y (hBuf hy)]
    rw [show (U x-deriv C x)-(U y-deriv C y)=(U x-U y)-(deriv C x-deriv C y) by ring]
    have H := hUL.dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq] at H
    exact (abs_sub _ _).trans ((add_le_add H (HL x (hBuf hx) y (hBuf hy))).trans_eq
      (by change (K : ℝ)*|x-y|+max (K : ℝ) h⁻¹*|x-y|=((K : ℝ)+max (K : ℝ) h⁻¹)*|x-y|; ring))
  let q₀ := fun x => q (projIcc c d hcd x)
  have hq₀ : LipschitzWith K' q₀ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (hql.dist_le_mul _ (projIcc c d hcd x).property _ (projIcc c d hcd y).property).trans
      (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one,one_mul,Subtype.dist_eq] using
        (LipschitzWith.projIcc hcd).dist_le_mul x y) K'.coe_nonneg)
  filter_upwards [ae_deriv_zero_on_zeros_of_lipschitz hq₀] with x hx hxi
  have hN : ∀ᶠ y in 𝓝 x, y ∈ Ioo c d := Ioo_mem_nhds hxi.1 hxi.2
  have hxI : x ∈ Icc c d := ⟨hxi.1.le,hxi.2.le⟩
  have hE := hBuf hxI
  have hAt (y : ℝ) (hy : y ∈ E) : C y=twoFootEnvelope G h y :=
    twoFootEnvelopeIn_eq_clipped_of_buffer hh hab hL hH ⟨hy.1.le,hy.2.le⟩
  have hHG (y : ℝ) (hy : y ∈ E) : G y=H y := by
    have H : 0 ≤ 4*h*L := by positivity
    have hr : y ∈ Icc a b := ⟨by linarith only [hy.1,H],by linarith only [hy.2,H]⟩
    unfold G
    rw [projIcc_of_mem hab hr]
  change deriv q x = if 0 < Δ x then deriv U x+1/h else 0
  by_cases hp : 0 < Δ x
  · rw [ite_eq_left hp]
    have HG : twoFootEnvelope G h x < G x := by rw [← hAt x hE,hHG x hE]; exact sub_pos.mp hp
    obtain ⟨l,r,hl,hr,hatt⟩ := twoFootEnvelope_interior_feet hh hL' HG
    let m := liftedChordSlope G h l r
    have hForm := twoFootEnvelope_eq_on_chord hh hL' hl hr hatt
    have hm (y : ℝ) (hy : y ∈ Ioo l r ∩ E) : deriv C y=m-y/h := by
      have hY : ∀ᶠ z in 𝓝 y, z ∈ E := Ioo_mem_nhds hy.2.1 hy.2.2
      have hZ : ∀ᶠ z in 𝓝 y, z ∈ Ioo l r := Ioo_mem_nhds hy.1.1 hy.1.2
      have hd : HasDerivAt
          (fun z => G l+l^2/(2*h)+(z-l)*m-z^2/(2*h)) (m-y/h) y := by
        simpa only [id_eq,one_mul] using
          (((((hasDerivAt_id y).sub_const l).mul_const m).const_add (G l+l^2/(2*h))).fun_sub
            (hasDerivAt_quadratic_lift h y))
      refine (hd.congr_of_eventuallyEq ?_).deriv
      filter_upwards [hY,hZ] with z hz hz'
      exact (hAt z hz).trans (hForm z ⟨hz'.1.le,hz'.2.le⟩)
    have hq' : q =ᶠ[𝓝 x] fun y => U y-(m-y/h) := by
      have hE' : ∀ᶠ y in 𝓝 x, y ∈ E := Ioo_mem_nhds hE.1 hE.2
      filter_upwards [Ioo_mem_nhds hl hr,hE'] with y hy hy'
      rw [hq y hy',hm y ⟨hy,hy'⟩]
    have hm₁ : HasDerivAt (fun y : ℝ => m-y/h) (-(1/h)) x := by
      simpa only [id_eq] using (((hasDerivAt_id x).div_const h).const_sub m)
    have Hd := ((hDU x).hasDerivAt.fun_sub hm₁).congr_of_eventuallyEq hq'
    simpa only [sub_neg_eq_add] using Hd.deriv
  · rw [ite_eq_right hp]
    have hcontact : C x=H x := by
      have H₀ := (twoFootEnvelope_gap_bound hh hL' x).1
      change 0 ≤ G x-twoFootEnvelope G h x at H₀
      rw [←hAt x hE,hHG x hE] at H₀
      exact (sub_nonneg.mp H₀).antisymm (sub_nonpos.mp (le_of_not_gt hp))
    have hqz : q x=0 := by rw [hq x hE,(HC x hE).2 hcontact,sub_self]
    have hEq : q₀ =ᶠ[𝓝 x] q := by
      filter_upwards [hN] with y hy
      change q (projIcc c d hcd y) = q y
      rw [projIcc_of_mem hcd ⟨hy.1.le,hy.2.le⟩]
    exact hEq.deriv_eq.symm.trans (hx (hEq.eq_of_nhds.trans hqz))


end KS.Stability
