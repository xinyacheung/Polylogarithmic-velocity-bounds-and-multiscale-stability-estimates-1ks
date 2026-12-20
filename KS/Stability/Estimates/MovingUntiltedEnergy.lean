import KS.Stability.Estimates.MovingPhysicalExponentialForm
import KS.Stability.PhysicalSpace.ActualChildGraphRate
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem width_curvature_integrable (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (z : TimeL2 T) :
    Integrable (fun r => (d (projIcc 0 T.val T.property r))⁻¹^4*‖z r‖^2) (timeMeasure T) := by
  let c : C(TimeInterval T,ℝ) := ⟨fun t => (d t)⁻¹^4,(d.continuous.inv₀ (fun t => (hd t).ne')).pow 4⟩
  have hc := c.continuous.comp (continuous_projIcc (h := T.property))
  exact (Lp.memLp z).norm.integrable_sq.bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall (fun r => c.norm_coe_le_norm (projIcc _ _ _ r)))
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ClampedEvolution φ hφ s l d v e M f)
theorem moving_untilted_energy (hs : 0<s) (hd : ∀ t,0<d t) (u k : ℝ) (hk : 1≤k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val)-u|≤k^3) :
    let θ := projIcc 0 T.val T.property
    let E := fun r => ‖W.path (θ r)‖^2
    let D := fun r => (d (θ r))⁻¹^4*‖W.curvature r‖^2
    ∀ a b,0≤a → a≤b → b<T.val → E b-E a+(∫ r in a..b,D r)≤128*k^4*(∫ r in a..b,E r) := by
  intro θ E D
  obtain ⟨bf,cf,hc⟩ := clamped_lower_coefficients φ hφ s hs l d hd v e
  let F := globalOperatorForce (explicitCurvatureTimeGenerator d hd bf cf) W.curvature
  let q := cellExpC 0
  let R := fixedWeightCurvature W q ((0:ℝ) • q) ((0:ℝ)^2 • q)
  have he := actual_fixed_weight_energy W q ((0:ℝ) • q) ((0:ℝ)^2 • q) hs hd bf cf hc (exp_derivative 0) (exp_derivative_second 0)
  have hf := forward_chronological_form φ hφ s l d hd v e M f W bf cf hc
  have h0 (p : CellL2) : cellMulC q p=p := cell_exp_zero p
  have hm0 (p : CellL2) : cellMulC (0 : C(ℝ,ℝ)) p=0 := by
    simpa only [zero_smul] using mulC_smul 0 q p
  have hR : ∀ᵐ r ∂timeMeasure T,R r=W.curvature r := by
    filter_upwards [fixed_weight_curvature_ae W q ((0:ℝ) • q) ((0:ℝ)^2 • q)] with r hr
    simpa only [R,fixedWeightCurvatureProfile,zero_pow (by decide : (2:ℕ)≠0),
      zero_smul,smul_zero,add_zero,h0,hm0] using hr
  have hrow : ∀ᵐ r ∂timeMeasure T,inner ℝ (F r) ((R+R) r)+D r≤128*k^4*E r := by
    filter_upwards [hf.2,clamped_curvature_zero_trace_jet W,time_extend_restrict W.curvature,hR,
      ae_restrict_of_ae (μ := volume) (s := Ioc (0:ℝ) T.val) (Lp.coeFn_add R R)] with r hF hjet hcur hr hadd
    let t := θ r
    have H := moving_physical_exponential_form φ hφ (s+t.val) (add_pos_of_pos_of_nonneg hs t.property.1)
      (l t) (d t) v e u 0 k (hd t) hk (by rw [abs_zero]; exact mul_nonneg (hd t).le (zero_le_one.trans hk))
      hjet (bf t) (cf t) (hc t) (hU t)
    have hF' := hF _ _ _ hjet
    rw [hcur] at hF'
    dsimp only at H
    simp only [mul_zero,zero_mul,zero_pow (by decide : (2:ℕ)≠0),zero_smul,add_zero,cell_exp_zero] at H
    rw [hadd,Pi.add_apply,inner_add_right,hr,hF']
    dsimp only [E,D,θ,t] at H ⊢
    linarith only [H]
  have hEi := (actual_clamped_path_memLp W).norm.integrable_sq
  have hDi := width_curvature_integrable d hd W.curvature
  have hJi : Integrable (fun r => inner ℝ (F r) ((R+R) r)) volume := MeasureTheory.L2.integrable_inner F (R+R)
  intro a b ha hab hb
  have hsub : Ioc a b ⊆ Ioc (0:ℝ) T.val := fun _ hr => ⟨ha.trans_lt hr.1,hr.2.trans hb.le⟩
  have hE : IntegrableOn E (Ioc a b) := hEi.mono_measure (Measure.restrict_mono_set (μ := volume) hsub)
  have hD : IntegrableOn D (Ioc a b) := hDi.mono_measure (Measure.restrict_mono_set (μ := volume) hsub)
  have hJ := hJi.mono_measure (Measure.restrict_le_self (s := Ioc a b))
  have HI := integral_mono_ae (hJ.add hD) (hE.const_mul (128*k^4))
    (ae_mono (Measure.restrict_mono_set (μ := volume) hsub) hrow)
  simp only [Pi.add_apply] at HI
  rw [integral_add hJ hD,integral_const_mul] at HI
  have HE := he a b ha hab hb
  change inner ℝ (W.path (θ b)) (cellMulC q (W.path (θ b)))-inner ℝ (W.path (θ a)) (cellMulC q (W.path (θ a)))=
    ∫ r in a..b,inner ℝ (F r) ((R+R) r) at HE
  rw [h0,h0,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,intervalIntegral.integral_of_le hab] at HE
  change E b-E a=_ at HE
  rw [HE,intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  exact HI
end KS.Stability