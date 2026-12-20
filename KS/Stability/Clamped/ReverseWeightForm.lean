import KS.Stability.Clamped.ReverseFixedWeightEnergy

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {g : CellL2}
  (W : ReverseClampedEvolution φ hφ s l d v e M g)

noncomputable def reverseWeightedBilinearDensity (q dq ddq : C(ℝ,ℝ))
    (b c : C(TimeInterval T,CellCoeffs)) (r : ℝ) : ℝ :=
  let t := projIcc 0 T.val T.property r
  let δ := d (timeReverse T t)
  let U := W.agePath t
  let dU := cellVolterra (W.ageCurvature r)
  let Z := reverseWeightCurvatureProfile W q dq ddq r
  2*((-δ⁻¹^4)*inner ℝ (W.ageCurvature r) Z + inner ℝ U
    ((-δ⁻¹^2) • Z + cellMultiplication (b t)
      (cellMulC q dU+cellMulC dq U)+cellMultiplication (c t) (cellMulC q U)))

/-- The integral density is the real original age bilinear form, including
reflected widths, both differentiated-weight terms and the full reaction. -/
theorem reverse_weighted_density_eq
    (hd : ∀ t,0<d t) (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (q dq ddq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x)
    (hdq : ∀ x,HasDerivAt dq (ddq x) x) :
    let B := explicitCurvatureTimeGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t)) b c
    let F := globalOperatorForce B W.ageCurvature
    let Z := reverseWeightCurvature W q dq ddq
    ∀ᵐ r ∂timeMeasure T,inner ℝ (F r) ((Z+Z) r)=reverseWeightedBilinearDensity W q dq ddq b c r := by
  intro B F Z
  have H := (reverse_physical_jet_bilinear_time_law φ hφ s l d hd v e M g W b c hc).2.2
  filter_upwards [H,W.toCurvaturePath.zero_trace_jet,
    global_operator_force_ae B W.ageCurvature,
    reverse_weight_curvature_ae W q dq ddq,
    ae_restrict_of_ae (μ := volume) (s := Ioc (0:ℝ) T.val) (Lp.coeFn_add Z Z)] with r hr hj hf hz ha
  have K := hr _ _ _ (zero_trace_jet_mul hj q dq ddq hq hdq)
  change F r=_ at hf
  change Z r=_ at hz
  rw [ha,Pi.add_apply,hz,hf,inner_add_right]
  let t := projIcc 0 T.val T.property r
  let z := reverseWeightCurvatureProfile W q dq ddq r
  let p := W.agePath t
  let j := cellVolterra (W.ageCurvature r)
  let δ := d (timeReverse T t)
  let X : ℝ := inner ℝ (B t (W.ageCurvature r)) z
  let R : ℝ := (-δ⁻¹^4)*inner ℝ (W.ageCurvature r) z + inner ℝ p
    ((-δ⁻¹^2) • z + cellMultiplication (b t)
      (cellMulC q j+cellMulC dq p)+cellMultiplication (c t) (cellMulC q p))
  have KK : X=R := K
  change X+X=2*R
  linarith only [KK]


/-- Fixed-weight energy with the full physical age form written out. Both
endpoints are actual slices, and age zero is the true terminal datum. -/
theorem reverse_fixed_weight_physical_energy
    (hs : 0<s) (hd : ∀ t,0<d t) (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (q dq ddq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x)
    (hdq : ∀ x,HasDerivAt dq (ddq x) x)
    (a u : ℝ) (ha : 0≤a) (hau : a≤u) (hu : u<T.val) :
    let θ := projIcc 0 T.val T.property
    inner ℝ (W.agePath (θ u)) (cellMulC q (W.agePath (θ u)))-
      inner ℝ (W.agePath (θ a)) (cellMulC q (W.agePath (θ a)))=
      ∫ r in a..u,reverseWeightedBilinearDensity W q dq ddq b c r := by
  intro θ
  have H := reverse_fixed_weight_energy W q dq ddq hs hd b c hc hq hdq a u ha hau hu
  refine H.trans ?_
  rw [intervalIntegral.integral_of_le hau,intervalIntegral.integral_of_le hau]
  apply integral_congr_ae
  exact ae_mono (Measure.restrict_mono_set (μ := (volume : Measure ℝ))
    (Ioc_subset_Ioc ha hu.le)) (reverse_weighted_density_eq W hd b c hc q dq ddq hq hdq)



end KS.Stability



