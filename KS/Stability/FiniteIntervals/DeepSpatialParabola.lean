import KS.Stability.FiniteIntervals.LocalDeepGeometry

open Set Filter
open scoped Topology

namespace KS.Stability

/-- A strictly deep, buffered spatial slice lies in one actual open
component. The same true finite envelope is exactly a parabola there. -/
theorem finiteTwoFoot_eq_parabola_on_deep_interval {H : ℝ → ℝ} {a b c d h L : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hh : 0 < h) (hL : 0 ≤ L)
    (hH : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |H x-H y| ≤ L*|x-y|)
    (hBuf : Icc c d ⊆ Icc (a+4*h*L) (b-4*h*L))
    (hDeep : ∀ x ∈ Icc c d, twoFootEnvelopeIn H h a b x < H x) :
    ∃ B p, ∀ x ∈ Icc c d, twoFootEnvelopeIn H h a b x = B+p*x-x^2/(2*h) := by
  let G := fun y => H (projIcc a b hab y)
  let C := twoFootEnvelope G h
  have hL' := clipped_height_lipschitz hab hL hH
  have hC (x : ℝ) (hx : x ∈ Icc c d) : twoFootEnvelopeIn H h a b x = C x :=
    twoFootEnvelopeIn_eq_clipped_of_buffer hh hab hL hH (hBuf hx)
  have hG (x : ℝ) (hx : x ∈ Icc c d) : G x = H x := by
    have H := hBuf hx
    have hB : 0 ≤ 4*h*L := by positivity
    have hI : x ∈ Icc a b := ⟨by linarith only [H.1,hB],by linarith only [H.2,hB]⟩
    unfold G
    rw [projIcc_of_mem hab hI]
  have hGap (x : ℝ) (hx : x ∈ Icc c d) : C x < G x := by
    rw [← hC x hx,hG x hx]
    exact hDeep x hx
  obtain ⟨l,r,hl,hr,_,hcr,_,hatt⟩ :=
    twoFootEnvelope_gap_component_feet_of_lipschitz hh hL' (hGap c ⟨le_rfl,hcd⟩)
  have hd : d < r := by
    by_contra! h
    exact (hGap r ⟨hr.le,h⟩).ne hcr
  let p := liftedChordSlope G h l r
  let B := G l+l^2/(2*h)-l*p
  refine ⟨B,p,?_⟩
  intro x hx
  rw [hC x hx]
  have H := twoFootEnvelope_eq_on_chord hh hL' hl hr hatt x
    ⟨hl.le.trans hx.1,hx.2.trans hd.le⟩
  change C x = G l+l^2/(2*h)+(x-l)*p-x^2/(2*h) at H
  rw [H]
  dsimp only [B]
  ring

/-- The first and second local jets of the actual finite storage
follow from its same attained parabola on the whole active spatial slice. -/
theorem finiteTwoFoot_deep_weight_local_jets {H : ℝ → ℝ} {a b c d h θ L x : ℝ}
    (hab : a ≤ b) (hh : 0 < h) (hL : 0 ≤ L) (hx : x ∈ Ioo c d)
    (hH : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, |H y-H z| ≤ L*|y-z|)
    (hBuf : Icc c d ⊆ Icc (a+4*h*L) (b-4*h*L))
    (hDeep : ∀ y ∈ Icc c d, twoFootEnvelopeIn H h a b y < H y)
    (hD : Differentiable ℝ H) (hDD : DifferentiableAt ℝ (deriv H) x) :
    let A := fun y => θ/2*(H y-twoFootEnvelopeIn H h a b y)
    HasDerivAt (deriv A) (θ/2*(deriv (deriv H) x+h⁻¹)) x := by
  dsimp only
  let A := fun y => θ/2*(H y-twoFootEnvelopeIn H h a b y)
  obtain ⟨B,p,hF⟩ := finiteTwoFoot_eq_parabola_on_deep_interval hab (hx.1.le.trans hx.2.le)
    hh hL hH hBuf hDeep
  have hN : ∀ᶠ y in 𝓝 x, y ∈ Ioo c d := Ioo_mem_nhds hx.1 hx.2
  have hN' : deriv A =ᶠ[𝓝 x] fun y => θ/2*(deriv H y-(p-y/h)) := by
    filter_upwards [hN] with y hy
    have hY : ∀ᶠ z in 𝓝 y, z ∈ Ioo c d := Ioo_mem_nhds hy.1 hy.2
    have hf' : HasDerivAt (fun z => B+p*z-z^2/(2*h)) (p-y/h) y := by
      simpa only [id_eq,mul_one] using
        ((((hasDerivAt_id y).const_mul p).const_add B).fun_sub (hasDerivAt_quadratic_lift h y))
    have hC : HasDerivAt (twoFootEnvelopeIn H h a b) (p-y/h) y :=
      hf'.congr_of_eventuallyEq (hY.mono fun z hz => hF z ⟨hz.1.le,hz.2.le⟩)
    have hA := ((hD y).hasDerivAt.fun_sub hC).const_mul (θ/2)
    exact hA.deriv
  have d0 : HasDerivAt (fun y : ℝ => p-y/h) (-h⁻¹) x := by
    simpa only [id_eq,one_div] using (((hasDerivAt_id x).div_const h).const_sub p)
  have H := (hDD.hasDerivAt.fun_sub d0).const_mul (θ/2)
  simpa only [sub_neg_eq_add] using H.congr_of_eventuallyEq hN'


end KS.Stability
