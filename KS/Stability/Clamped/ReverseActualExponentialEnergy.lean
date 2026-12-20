import KS.Stability.Clamped.ReverseExponentialForm
import KS.Stability.Clamped.ReverseFixedWeightEnergy

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left d v M : ℝ} {f : CellL2}
  (W : ReverseClampedEvolution φ hφ s (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) v 0 M f)

/-- A true reverse-age finite Galilean window. The frequency cap k controls physical
drift and physical exponential frequency, not reference-cell coefficients.
The solution's original slope-cap parameter M does not enter the rate. -/
theorem reverse_actual_exponential_energy (hs : 0<s) (hd : 0<d)
    (β k : ℝ) (hk : 1≤k) (hβ : |β|≤d*k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3) :
    let θ := projIcc 0 T.val T.property
    let E := fun r => ‖cellExp β (W.agePath (θ r))‖^2
    let Z := reverseWeightCurvature W (cellExpC β)
      (β • cellExpC β) (β^2 • cellExpC β)
    ∀ a b : ℝ,0≤a → a≤b → b<T.val →
      E b-E a+(∫ r in a..b,d⁻¹^4*‖Z r‖^2)≤128*k^4*(∫ r in a..b,E r) := by
  intro θ E Z
  let l := affineWall T left v
  let dw := ContinuousMap.const (TimeInterval T) d
  have hdval (t : TimeInterval T) : dw t=d := rfl
  have hdw : ∀ t : TimeInterval T,0<dw t := fun _ => hd
  obtain ⟨bf,cf,hc⟩ := reverse_lower_coefficients φ hφ s hs l dw hdw v 0
  let B := explicitCurvatureTimeGenerator (dw.comp (timeReverse T)) (fun t => hdw (timeReverse T t)) bf cf
  let F := globalOperatorForce B W.ageCurvature
  let q := cellExpC (2*β)
  let R := reverseWeightCurvature W q ((2*β) • q) ((2*β)^2 • q)
  have hf := (reverse_physical_jet_bilinear_time_law φ hφ s l dw hdw v 0 M f W bf cf hc).2.2
  have henergy := reverse_fixed_weight_energy W q ((2*β) • q) ((2*β)^2 • q)
    hs hdw bf cf hc (exp_derivative (2*β)) (exp_derivative_second (2*β))
  have he (r : ℝ) : E r=inner ℝ (W.agePath (θ r)) (cellMulC q (W.agePath (θ r))) := by
    change ‖cellExp β (W.agePath (θ r))‖^2=_
    rw [← real_inner_self_eq_norm_sq]
    exact exp_inner β _ _
  have htwo : 2*(2*β)=4*β := by ring
  have hsq : (2*β)^2=4*β^2 := by ring
  have hrow : ∀ᵐ r ∂timeMeasure T,
      inner ℝ (F r) ((R+R) r)+d⁻¹^4*‖Z r‖^2≤128*k^4*E r := by
    filter_upwards [hf,W.toCurvaturePath.zero_trace_jet,
      global_operator_force_ae B W.ageCurvature,
      reverse_weight_curvature_ae W q ((2*β) • q) ((2*β)^2 • q),
      reverse_weight_curvature_ae W (cellExpC β) (β • cellExpC β) (β^2 • cellExpC β),
      ae_restrict_of_ae (μ := volume) (s := Ioc (0:ℝ) T.val) (Lp.coeFn_add R R)] with r hF hjet hForce hR hZ hadd
    let t := θ r
    let p := W.agePath t
    let dp := cellVolterra (W.ageCurvature r)
    let z := W.ageCurvature r
    have hR' : R r=cellExp (2*β) z+(4*β) • cellExp (2*β) dp+
        (4*β^2) • cellExp (2*β) p := by
      change R r=_ at hR
      rw [hR]
      simp only [reverseWeightCurvatureProfile,cellExp,q,mulC_smul,smul_smul,htwo,hsq]
      rfl
    have hZ' : Z r=cellExp β z+(2*β) • cellExp β dp+β^2 • cellExp β p := by
      simpa only [reverseWeightCurvatureProfile,cellExp,mulC_smul,smul_smul] using hZ
    have hjet' : CellZeroTraceJet p dp z := hjet
    have HQ := exp_zero_trace_jet hjet' (2*β)
    rw [htwo,hsq] at HQ
    have hF' := hF _ _ _ HQ
    have hb : ‖bf t‖≤k^3/d := by
      apply (ContinuousMap.norm_le _ (div_nonneg (pow_nonneg (le_trans zero_le_one hk) _) hd.le)).mpr
      intro y
      have HC := (hc t y).1
      rw [hdval (timeReverse T t)] at HC
      simp only [zero_mul,add_zero] at HC
      rw [Real.norm_eq_abs,HC,abs_div,abs_of_pos hd]
      rw [abs_sub_comm v (physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d*y.val))]
      exact div_le_div_of_nonneg_right (hU (timeReverse T t) y) hd.le
    have hcf : cf t=0 := by
      ext y
      simpa only [zero_div,ContinuousMap.zero_apply] using (hc t y).2
    have HB := reverse_exponential_form_bound hjet' d β k hd hk hβ (bf t) hb
    have hF'' : inner ℝ (F r)
        (cellExp (2*β) z+(4*β) • cellExp (2*β) dp+(4*β^2) • cellExp (2*β) p)=
        (-d⁻¹^4)*inner ℝ z
          (cellExp (2*β) z+(4*β) • cellExp (2*β) dp+(4*β^2) • cellExp (2*β) p)+
        inner ℝ p ((-d⁻¹^2) •
          (cellExp (2*β) z+(4*β) • cellExp (2*β) dp+(4*β^2) • cellExp (2*β) p)+
          cellMultiplication (bf t) (cellExp (2*β) dp+(2*β) • cellExp (2*β) p)) := by
      change F r=_ at hForce
      rw [hForce]
      have H := hF'
      change inner ℝ (B (θ r) z) _ = (-d⁻¹^4)*inner ℝ z _ +
        inner ℝ p ((-d⁻¹^2) • _+cellMultiplication (bf t) _+
          cellMultiplication (cf t) _) at H
      rw [hcf,map_zero,zero_apply,add_zero] at H
      exact H
    rw [hadd,Pi.add_apply,inner_add_right,hR',hZ',hF'']
    dsimp only [E,θ,t,p,dp,z] at HB ⊢
    nlinarith only [HB]
  have hEm : MemLp (fun r => cellExp β (W.agePath (θ r))) 2 (timeMeasure T) :=
    fixed_clm_time_memLp (cellExp β) _ (reverse_age_path_memLp W)
  have hEi : Integrable E (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm hEm.aestronglyMeasurable).mp hEm
  have hZi : Integrable (fun r => ‖Z r‖^2) (volume : Measure ℝ) := (Lp.memLp Z).norm.integrable_sq
  have hJi : Integrable (fun r => inner ℝ (F r) ((R+R) r)) (volume : Measure ℝ) :=
    MeasureTheory.L2.integrable_inner F (R+R)
  intro a b ha hab hb
  have hsub : Ioc a b ⊆ Ioc (0:ℝ) T.val :=
    fun _ hr => ⟨ha.trans_lt hr.1,hr.2.trans hb.le⟩
  have hEr : Integrable E (volume.restrict (Ioc a b)) :=
    hEi.mono_measure (Measure.restrict_mono_set (μ := (volume : Measure ℝ)) hsub)
  have hJr := hJi.mono_measure (Measure.restrict_le_self (s := Ioc a b))
  have hZr := (hZi.const_mul (d⁻¹^4)).mono_measure (Measure.restrict_le_self (s := Ioc a b))
  have HI := integral_mono_ae (hJr.add hZr) (hEr.const_mul (128*k^4))
    (ae_mono (Measure.restrict_mono_set (μ := (volume : Measure ℝ)) hsub) hrow)
  simp only [Pi.add_apply] at HI
  rw [integral_add hJr hZr] at HI
  simp only [integral_const_mul] at HI
  have HE := henergy a b ha hab hb
  change inner ℝ (W.agePath (θ b)) (cellMulC q (W.agePath (θ b)))-
    inner ℝ (W.agePath (θ a)) (cellMulC q (W.agePath (θ a)))=
      ∫ r in a..b,inner ℝ (F r) ((R+R) r) at HE
  rw [← he b,← he a,intervalIntegral.integral_of_le hab] at HE
  rw [HE,intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  simpa only [integral_const_mul] using HI



end KS.Stability
