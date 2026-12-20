import KS.Stability.Estimates.ConservativeDaviesGenerator
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffSource

open Set MeasureTheory
namespace KS.Stability

/-- Cut spatial generator for a conservative convolution. The drift error
is in the undifferentiated flux, paired against one derivative of the
test; all other errors contain spatial cutoff derivatives. -/
theorem conservative_cut_flux (χ V F U : ℝ → ℝ)
    (hχ : ContDiff ℝ 4 χ) (hV : ContDiff ℝ 4 V) (hF : ContDiff ℝ 1 F)
    (hU : Continuous U) (m o k : ℝ) (hm : |m|=1) (hk : 1 ≤ k)
    {a b : ℝ} (hab : a ≤ b) (ha : χ a = 0) (hb : χ b = 0)
    (hda : deriv χ a = 0) (hdb : deriv χ b = 0)
    (hcap : ∀ x ∈ Icc a b, |U x| ≤ k^3) :
    let w := daviesWeight m o
    let Y := χ*V
    let J := fun x => deriv w x*Y x+w x*deriv Y x
    let G := fun x => -iteratedDeriv 4 V x-iteratedDeriv 2 V x-deriv F x
    let R := fun x => w x*Y x*linearizedHeightCutoffSource χ V 0 x +
      χ x*(F x-U x*V x)*J x + w x*Y x*deriv χ x*F x
    (∫ x in a..b, w x*Y x*(χ x*G x)) +
      (∫ x in a..b, w x*(iteratedDeriv 2 Y x)^2)/4 ≤
      29*k^4*(∫ x in a..b,w x*(Y x)^2) + ∫ x in a..b,R x := by
  intro w Y J G R
  have hw := (davies_weight_caps m o).1
  have hy : ContDiff ℝ 4 Y := hχ.mul hV
  have dy (x : ℝ) : deriv Y x = deriv χ x*V x+χ x*deriv V x :=
    (((hχ.differentiable (by decide) x).hasDerivAt).fun_mul ((hV.differentiable (by decide) x).hasDerivAt)).deriv
  have H := conservative_davies_generator m o hm Y U hy hU k hk hab
    (by change χ a*V a=0; rw [ha,zero_mul]) (by change χ b*V b=0; rw [hb,zero_mul])
    (by simp [dy,hda,ha]) (by simp [dy,hdb,hb]) hcap
  let L := fun x => w x*Y x*(-iteratedDeriv 4 Y x-iteratedDeriv 2 Y x)
  let B := fun x => U x*Y x*J x
  let Λ := fun x => w x*Y x*χ x*F x
  have hΛ : ContDiff ℝ 1 Λ := (((hw.of_le (by decide)).mul (hy.of_le (by decide))).mul (hχ.of_le (by decide))).mul hF
  have hder (x : ℝ) : deriv Λ x = (J x*χ x+w x*Y x*deriv χ x)*F x+w x*Y x*χ x*deriv F x := by
    have h1 := (hw.differentiable (by decide) x).hasDerivAt.fun_mul (hy.differentiable (by decide) x).hasDerivAt
    have h2 := h1.fun_mul (hχ.differentiable (by decide) x).hasDerivAt
    exact (h2.fun_mul (hF.differentiable (by decide) x).hasDerivAt).deriv
  have hzero : (∫ x in a..b, deriv Λ x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hΛ.differentiable (by decide) x).hasDerivAt)
      ((hΛ.continuous_deriv (by decide)).intervalIntegrable _ _)]
    simp [Λ,ha,hb]
  have he (x : ℝ) : w x*Y x*(χ x*G x) = L x+B x+R x-deriv Λ x := by
    have hc := linearizedHeightCutoffSource_eq χ V 0 hχ hV x
    simp only [Pi.zero_apply,zero_mul,sub_zero] at hc
    change χ x*(-iteratedDeriv 4 V x-iteratedDeriv 2 V x) =
      -iteratedDeriv 4 Y x-iteratedDeriv 2 Y x+linearizedHeightCutoffSource χ V 0 x at hc
    rw [hder]
    dsimp only [L,B,R,G]
    have hY : Y x=χ x*V x := rfl
    linear_combination (norm := ring_nf) w x*Y x*hc - (U x*J x)*hY
  have hi {p : ℝ → ℝ} (h : Continuous p) := h.intervalIntegrable (μ := volume) a b
  have cL : Continuous L := (hw.continuous.mul hy.continuous).mul
    ((hy.continuous_iteratedDeriv 4 (by decide)).neg.sub (hy.continuous_iteratedDeriv 2 (by decide)))
  have cJ : Continuous J := ((hw.continuous_deriv (by decide)).mul hy.continuous).add
    (hw.continuous.mul (hy.continuous_deriv (by decide)))
  have cB : Continuous B := (hU.mul hy.continuous).mul cJ
  have cS : Continuous (linearizedHeightCutoffSource χ V 0) := by
    unfold linearizedHeightCutoffSource
    fun_prop (disch := decide)
  have c1 := (hw.continuous.mul hy.continuous).mul cS
  have c2 := (hχ.continuous.mul (hF.continuous.sub (hU.mul hV.continuous))).mul cJ
  have c3 := ((hw.continuous.mul hy.continuous).mul (hχ.continuous_deriv (by decide))).mul hF.continuous
  have cR : Continuous R := (c1.add c2).add c3
  simp_rw [he]
  rw [intervalIntegral.integral_sub (f := fun x => L x+B x+R x) (hi ((cL.add cB).add cR)) (hi (hΛ.continuous_deriv (by decide))),
      intervalIntegral.integral_add (f := fun x => L x+B x) (hi (cL.add cB)) (hi cR),
      intervalIntegral.integral_add (hi cL) (hi cB),hzero,sub_zero]
  change (∫ x in a..b,L x)+(∫ x in a..b,B x)+_ ≤ _ at H
  linarith only [H]

end KS.Stability