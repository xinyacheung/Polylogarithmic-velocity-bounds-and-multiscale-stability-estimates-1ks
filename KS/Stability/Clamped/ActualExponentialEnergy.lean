import KS.Stability.Clamped.PhysicalExponentialForm

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left d v M : ℝ} {f : CellL2}
  (W : ClampedEvolution φ hφ s (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) v 0 M f)

/-- A true finite Galilean window. The frequency cap k controls physical
drift and physical exponential frequency, not reference-cell coefficients.
The solution's original slope-cap parameter M does not enter the rate. -/
theorem actual_exponential_energy (hs : 0<s) (hd : 0<d)
    (β k : ℝ) (hk : 1≤k) (hβ : |β|≤d*k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3) :
    let θ := projIcc 0 T.val T.property
    let E := fun r => ‖cellExp β (W.path (θ r))‖^2
    let Z := fixedWeightCurvature W (cellExpC β)
      (β • cellExpC β) (β^2 • cellExpC β)
    ∀ a b : ℝ,0≤a → a≤b → b<T.val →
      E b-E a+(∫ r in a..b,d⁻¹^4*‖Z r‖^2)≤128*k^4*(∫ r in a..b,E r) := by
  intro θ E Z
  let l := affineWall T left v
  let dw := ContinuousMap.const (TimeInterval T) d
  have hdval (t : TimeInterval T) : dw t=d := rfl
  have hdw : ∀ t : TimeInterval T,0<dw t := fun _ => hd
  obtain ⟨bf,cf,hc⟩ := clamped_lower_coefficients φ hφ s hs l dw hdw v 0
  let F := globalOperatorForce (explicitCurvatureTimeGenerator dw hdw bf cf) W.curvature
  let q := cellExpC (2*β)
  let R := fixedWeightCurvature W q ((2*β) • q) ((2*β)^2 • q)
  have hf := forward_chronological_form φ hφ s l dw hdw v 0 M f W bf cf hc
  have henergy := actual_fixed_weight_energy W q ((2*β) • q) ((2*β)^2 • q)
    hs hdw bf cf hc (exp_derivative (2*β)) (exp_derivative_second (2*β))
  have he (r : ℝ) : E r=inner ℝ (W.path (θ r)) (cellMulC q (W.path (θ r))) := by
    change ‖cellExp β (W.path (θ r))‖^2=_
    rw [← real_inner_self_eq_norm_sq]
    exact exp_inner β _ _
  have htwo : 2*(2*β)=4*β := by ring
  have hsq : (2*β)^2=4*β^2 := by ring
  have hrow : ∀ᵐ r ∂timeMeasure T,
      inner ℝ (F r) ((R+R) r)+d⁻¹^4*‖Z r‖^2≤128*k^4*E r := by
    filter_upwards [hf.2,clamped_curvature_zero_trace_jet W,
      time_extend_restrict W.curvature,
      fixed_weight_curvature_ae W q ((2*β) • q) ((2*β)^2 • q),
      fixed_weight_curvature_ae W (cellExpC β) (β • cellExpC β) (β^2 • cellExpC β),
      ae_restrict_of_ae (μ := volume) (s := Ioc (0:ℝ) T.val) (Lp.coeFn_add R R)] with r hF hjet hcur hR hZ hadd
    let t := θ r
    let p := W.path t
    let dp := cellVolterra (W.curvature r)
    let z := W.curvature r
    have hR' : R r=cellExp (2*β) z+(4*β) • cellExp (2*β) dp+
        (4*β^2) • cellExp (2*β) p := by
      change R r=_ at hR
      rw [hR]
      simp only [fixedWeightCurvatureProfile,cellExp,q,mulC_smul,smul_smul,htwo,hsq]
      rfl
    have hZ' : Z r=cellExp β z+(2*β) • cellExp β dp+β^2 • cellExp β p := by
      simpa only [fixedWeightCurvatureProfile,cellExp,mulC_smul,smul_smul] using hZ
    have HQ := exp_zero_trace_jet hjet (2*β)
    rw [htwo,hsq] at HQ
    have hF' := hF _ _ _ HQ
    rw [hcur] at hF'
    have HC : ∀ y : Icc (0:ℝ) 1,
        bf t y= -(v-physicalKSHeightSlope φ hφ (s+t.val) (l t+d*y.val))/d ∧
        cf t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d*y.val) := by
      intro y
      have HH := hc t y
      rw [hdval t] at HH
      simpa only [zero_mul,add_zero,zero_div,sub_zero] using HH
    have HB := physical_exponential_form_bound φ hφ (s+t.val)
      (add_pos_of_pos_of_nonneg hs t.property.1) (l t) d v β k hd hk hβ hjet (bf t) (cf t) HC (hU t)
    rw [hdval (projIcc 0 T.val T.property r)] at hF'
    rw [hadd,Pi.add_apply,inner_add_right,hR',hZ',hF']
    dsimp only [E,θ,t,p,dp,z] at HB ⊢
    nlinarith only [HB]
  have hEm : MemLp (fun r => cellExp β (W.path (θ r))) 2 (timeMeasure T) :=
    fixed_clm_time_memLp (cellExp β) _ (actual_clamped_path_memLp W)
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
  change inner ℝ (W.path (θ b)) (cellMulC q (W.path (θ b)))-
    inner ℝ (W.path (θ a)) (cellMulC q (W.path (θ a)))=
      ∫ r in a..b,inner ℝ (F r) ((R+R) r) at HE
  rw [← he b,← he a,intervalIntegral.integral_of_le hab] at HE
  rw [HE,intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  simpa only [integral_const_mul] using HI


end KS.Stability
