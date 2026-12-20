module

public import KS.Semigroup.L2HigherSmoothing
public import KS.Semigroup.EndpointContinuity
import Mathlib.Topology.EMetricSpace.Lipschitz

/-! # Positive-time joint continuity of the actual L² derivative evolution -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

theorem evolutionD1_add_apply (η : ℝ) (t s : ℝ≥0) (hs : 0 < s) (f : L2) :
    evolutionD1 η (t + s) (add_pos_of_nonneg_of_pos zero_le hs) f =
      evolution η t (evolutionD1 η s hs f) := by
  apply fourierL2.injective
  apply Lp.ext
  filter_upwards [coeFn_fourierL2_evolutionD1 η (t + s) (add_pos_of_nonneg_of_pos zero_le hs) f,
    coeFn_fourierL2_evolution η t (evolutionD1 η s hs f),
    coeFn_fourierL2_evolutionD1 η s hs f] with ω hsum ht hsω
  simp only [hsum, ht, hsω, derivativeFrequencyMultiplier, frequencyMultiplier_add,
    mul_assoc, mul_left_comm, mul_comm]

theorem evolutionD2_add_apply (η : ℝ) (t s : ℝ≥0) (hs : 0 < s) (f : L2) :
    evolutionD2 η (t + s) (add_pos_of_nonneg_of_pos zero_le hs) f =
      evolution η t (evolutionD2 η s hs f) := by
  apply fourierL2.injective
  apply Lp.ext
  filter_upwards [coeFn_fourierL2_evolutionD2 η (t + s) (add_pos_of_nonneg_of_pos zero_le hs) f,
    coeFn_fourierL2_evolution η t (evolutionD2 η s hs f),
    coeFn_fourierL2_evolutionD2 η s hs f] with ω hsum ht hsω
  simp only [hsum, ht, hsω, secondFrequencyMultiplier, frequencyMultiplier_add,
    mul_assoc, mul_comm]

theorem evolutionD3_add_apply (η : ℝ) (t s : ℝ≥0) (hs : 0 < s) (f : L2) :
    evolutionD3 η (t + s) (add_pos_of_nonneg_of_pos zero_le hs) f =
      evolution η t (evolutionD3 η s hs f) := by
  apply fourierL2.injective
  apply Lp.ext
  filter_upwards [coeFn_fourierL2_evolutionD3 η (t + s) (add_pos_of_nonneg_of_pos zero_le hs) f,
    coeFn_fourierL2_evolution η t (evolutionD3 η s hs f),
    coeFn_fourierL2_evolutionD3 η s hs f] with ω hsum ht hsω
  simp only [hsum, ht, hsω, thirdFrequencyMultiplier, frequencyMultiplier_add,
    mul_assoc, mul_comm]

theorem continuous_evolution_joint (η : ℝ) :
    Continuous (fun p : ℝ≥0 × L2 => evolution η p.1 p.2) := by
  let scale : ℝ≥0 → ℝ := fun t => Real.exp ((1 / 4 - η) * (t : ℝ))
  let normalized : ℝ≥0 × L2 → L2 := fun p => (scale p.1)⁻¹ • evolution η p.1 p.2
  have hscale : Continuous scale := Real.continuous_exp.comp
    (continuous_const.mul NNReal.continuous_coe)
  have hpos (t : ℝ≥0) : 0 < scale t := Real.exp_pos _
  have hnormalized : Continuous normalized := by
    apply continuous_prod_of_continuous_lipschitzWith' _ 1
    · intro t
      apply lipschitzWith_iff_norm_sub_le.mpr
      intro f g
      change ‖(scale t)⁻¹ • evolution η t f - (scale t)⁻¹ • evolution η t g‖ ≤
        ((1 : ℝ≥0) : ℝ) * ‖f - g‖
      rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hpos t)), NNReal.coe_one, one_mul]
      calc
        (scale t)⁻¹ * ‖evolution η t (f - g)‖ ≤ (scale t)⁻¹ * (scale t * ‖f - g‖) :=
          mul_le_mul_of_nonneg_left (norm_evolution_apply_le η t (f - g))
            (inv_nonneg.mpr (hpos t).le)
        _ = ‖f - g‖ := by rw [← mul_assoc, inv_mul_cancel₀ (hpos t).ne', one_mul]
    · intro f
      exact (hscale.inv₀ (fun t => (hpos t).ne')).smul (continuous_evolution η f)
  refine ((hscale.comp continuous_fst).smul hnormalized).congr ?_
  intro p
  change scale p.1 • ((scale p.1)⁻¹ • evolution η p.1 p.2) = evolution η p.1 p.2
  rw [smul_smul, mul_inv_cancel₀ (hpos p.1).ne', one_smul]

theorem continuous_derivativeEvolution_of_add (η : ℝ) (B : PositiveTime → L2 →L[ℂ] L2)
    (hB : ∀ (t : ℝ≥0) (s : PositiveTime) (f : L2),
      B ⟨t + s.val, add_pos_of_nonneg_of_pos zero_le s.property⟩ f = evolution η t (B s f)) :
    Continuous (fun p : PositiveTime × L2 => B p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let ε : PositiveTime := ⟨p.1.val / 2, half_pos p.1.property⟩
  let clock : PositiveTime × L2 → ℝ := fun q => (q.1.val : ℝ)
  let lag : PositiveTime × L2 → ℝ≥0 := fun q => Real.toNNReal (clock q - (ε.val : ℝ))
  have hclock : Continuous clock :=
    NNReal.continuous_coe.comp (continuous_subtype_val.comp continuous_fst)
  have hlag : Continuous lag := continuous_real_toNNReal.comp (hclock.sub continuous_const)
  have hlocal := (continuous_evolution_joint η).comp
    (hlag.prodMk ((B ε).continuous.comp continuous_snd))
  refine hlocal.continuousAt.congr ?_
  have hnear : (ε.val : ℝ) < clock p := show ε.val < p.1.val from half_lt_self p.1.property
  filter_upwards [(hclock.tendsto p).eventually (eventually_gt_nhds hnear)] with q hq
  have hsplit : lag q + ε.val = q.1.val := by
    apply Subtype.ext
    change (lag q : ℝ) + (ε.val : ℝ) = clock q
    rw [show (lag q : ℝ) = clock q - (ε.val : ℝ) from
      Real.coe_toNNReal _ (sub_nonneg.mpr hq.le), sub_add_cancel]
  calc
    evolution η (lag q) (B ε q.2) =
        B ⟨lag q + ε.val, add_pos_of_nonneg_of_pos zero_le ε.property⟩ q.2 :=
      (hB (lag q) ε q.2).symm
    _ = B q.1 q.2 := congrArg (fun s : PositiveTime => B s q.2) (Subtype.ext hsplit)

theorem continuous_evolutionD1_joint (η : ℝ) :
    Continuous (fun p : PositiveTime × L2 => evolutionD1 η p.1.val p.1.property p.2) :=
  continuous_derivativeEvolution_of_add η (fun s => evolutionD1 η s.val s.property)
    (fun t s f => evolutionD1_add_apply η t s.val s.property f)

theorem continuous_evolutionD2_joint (η : ℝ) :
    Continuous (fun p : PositiveTime × L2 => evolutionD2 η p.1.val p.1.property p.2) :=
  continuous_derivativeEvolution_of_add η (fun s => evolutionD2 η s.val s.property)
    (fun t s f => evolutionD2_add_apply η t s.val s.property f)

theorem continuous_evolutionD3_joint (η : ℝ) :
    Continuous (fun p : PositiveTime × L2 => evolutionD3 η p.1.val p.1.property p.2) :=
  continuous_derivativeEvolution_of_add η (fun s => evolutionD3 η s.val s.property)
    (fun t s f => evolutionD3_add_apply η t s.val s.property f)

end KS
