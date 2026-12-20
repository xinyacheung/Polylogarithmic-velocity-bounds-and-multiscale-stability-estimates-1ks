import KS.Stability.Localization.StrongFourthAscoli
import KS.Stability.Localization.LateBoxMasses
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace KS.Stability
local instance : Fact (1≤(4:ℝ≥0∞)) := ⟨by norm_num⟩
theorem local_fourth_distance {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (u v : Lp ℝ 4 μ) : dist u v ^ 4=∫ z,(u z-v z)^4 ∂μ := by
  let f : Lp ℝ 4 μ := u-v
  have P := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [dist_eq_norm,Lp.norm_def]
  change ((eLpNorm f 4 μ).toReal)^4=_
  rw [P]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  let I := ∫ z,‖f z‖^4 ∂μ
  have H : 0≤I := integral_nonneg (fun z => by positivity)
  change (ENNReal.ofReal (I^(1/4:ℝ))).toReal^4=_
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg H _),←Real.rpow_natCast,←Real.rpow_mul H]
  norm_num
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with z hz
  change (u-v) z=u z-v z at hz
  change |(u-v) z|^4=(u z-v z)^4
  rw [hz,←abs_pow,abs_of_nonneg (by positivity)]
/-- Compact reconstruction on a closed box, measured on the original
product measure. The pullback need only agree with the physical field
almost everywhere on that box. -/
theorem local_compact_fourth_pullback
    {Z A : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [MetricSpace A] [CompactSpace A]
    (μ : Measure Z) [IsFiniteMeasure μ] (π : C(Z,A)) (u : ℕ → Lp ℝ 4 μ)
    (smooth : ∀ ε : ℝ,0<ε → ∃ (v : ℕ → A →ᵇ ℝ) (K : ℝ≥0) (M : ℝ),
      (∀ n,LipschitzWith K (v n)) ∧ (∀ n z, |v n z|≤M) ∧
      ∀ᶠ n in atTop,(∫ z,(u n z-v n (π z))^4 ∂μ)<ε^4) :
    ∃ w : Lp ℝ 4 μ,∃ sub : ℕ→ℕ, StrictMono sub ∧ Tendsto (u ∘ sub) atTop (𝓝 w) := by
  apply local_strong_subsequence_of_approximations
  intro ε hp
  obtain ⟨v,K,M,lip,cap,near⟩ := smooth ε hp
  let pull := BoundedContinuousFunction.compContinuousCLM ℝ ℝ π
  let T := BoundedContinuousFunction.toLp (E:=ℝ) 4 μ ℝ
  refine ⟨fun n => T (pull (v n)),?_,?_⟩
  · let S := range v
    have equi : Equicontinuous (fun f : S => ((f.val : A →ᵇ ℝ) : A → ℝ)) := by
      apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ K
      rintro ⟨_,n,rfl⟩; exact lip n
    have comp := BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc S
      (by rintro _ z ⟨n,rfl⟩; exact abs_le.mp (cap n z)) equi
    apply (comp.image (T.continuous.comp pull.continuous)).totallyBounded.subset
    rintro _ ⟨n,rfl⟩; exact ⟨v n,subset_closure (mem_range_self n),rfl⟩
  · filter_upwards [near] with n hn
    have eq : dist (u n) (T (pull (v n)))^4=(∫ z,(u n z-v n (π z))^4 ∂μ) := by
      rw [local_fourth_distance]
      apply integral_congr_ae
      filter_upwards [BoundedContinuousFunction.coeFn_toLp (p:=4) (μ:=μ) (𝕜:=ℝ) (pull (v n))] with z hz
      rw [hz]; rfl
    by_contra fail
    exact (not_lt_of_ge (pow_le_pow_left₀ hp.le (le_of_not_gt fail) 4)) (eq.trans_lt hn)
end KS.Stability


