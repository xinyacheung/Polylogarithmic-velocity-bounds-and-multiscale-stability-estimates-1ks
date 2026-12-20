import KS.Stability.Localization.JointHeightVelocityCompactness
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal Topology
namespace KS.Stability
/-- Clipping an a.e. bounded late limit produces an everywhere bounded
representative on the small box while preserving its fourth convergence.
The terminal point is the same space-time origin as the original limit. -/
theorem local_fourth_clipped_subbox {a b B l : ℝ} (bp : 0≤B)
    (lp : 0<l) (small : l<1/8) (left : a≤ -l) (right : 0≤b) (U : ℕ→ℝ→ℝ→ℝ) :
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    ∀ w : Lp ℝ 4 μ,
    (∀ n,MemLp (Function.uncurry (U n)) 4 μ) →
    (∀ᵐ z ∂μ,z.1∈Icc (-1/4:ℝ) 0 → z.2∈Ioo (-1/8:ℝ) (1/8) → |w z|≤B) →
    Tendsto (fun n => ∫ z,(U n z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) →
    ∃ v : ℝ×ℝ→ℝ, Measurable v ∧ (∀ z,|v z|≤B) ∧
      Tendsto (fun n => ∫ t in -l..0,∫ x in -l..l,|U n t x-v (t,x)|^4) atTop (𝓝 0) := by
  intro μ w um bound lim
  let v := fun z : ℝ×ℝ => max (-B) (min B (w z))
  have vm : Measurable v := measurable_const.max (measurable_const.min (Lp.stronglyMeasurable w).measurable)
  have vb (z) : |v z|≤B := abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  refine ⟨v,vm,vb,?_⟩
  let ν := (volume.restrict (Ioc (-l) 0)).prod (volume.restrict (Ioc (-l) l))
  have box : Ioc (-l) (0:ℝ) ×ˢ Ioc (-l) l ⊆ Ioc a b ×ˢ Ioc (-(1/2):ℝ) (1/2) :=
    prod_mono (Ioc_subset_Ioc left right) (Ioc_subset_Ioc (by linarith) (by linarith))
  have leμ : ν≤μ := by dsimp only [ν,μ]; rw [Measure.prod_restrict,Measure.prod_restrict]; exact Measure.restrict_mono box le_rfl
  have inside : ∀ᵐ z ∂ν,z∈Ioc (-l) (0:ℝ) ×ˢ Ioc (-l) l := by
    dsimp only [ν]; rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have eqv : v=ᵐ[ν] w := by
    filter_upwards [inside,ae_mono leμ bound] with z hz hz'
    obtain ⟨⟨t₁,t₂⟩,⟨x₁,x₂⟩⟩ := hz
    obtain ⟨lo,hi⟩ := abs_le.mp (hz' ⟨by linarith,t₂⟩ ⟨by linarith,by linarith⟩)
    simp only [v,min_eq_right hi,max_eq_right lo]
  let e := fun (n : ℕ) (z : ℝ×ℝ) => (U n z.1 z.2-w z)^4
  have ei (n : ℕ) : Integrable (e n) μ := by
    have d := (um n).sub (Lp.memLp w)
    have h := MemLp.integrable_norm_pow (p:=4) d (by decide)
    simpa only [e,Pi.sub_apply,Function.uncurry_def,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using h
  have eq (n : ℕ) : (fun z : ℝ×ℝ => |U n z.1 z.2-v z|^4)=ᵐ[ν] e n := by
    filter_upwards [eqv] with z hz
    simp only [hz,e,Even.pow_abs (by decide : Even 4)]
  have enon (n : ℕ) : ∀ z,0≤e n z := fun z => by dsimp [e]; positivity
  have tend : Tendsto (fun n => ∫ z,e n z ∂ν) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg (enon n)) (fun n => integral_mono_measure leμ (Eventually.of_forall (enon n)) (ei n)) lim
  apply tend.congr
  intro n
  rw [←integral_congr_ae (eq n),integral_prod _ (((ei n).mono_measure leμ).congr (eq n).symm)]
  simp only [intervalIntegral.integral_of_le (by linarith : -l≤0),intervalIntegral.integral_of_le (by linarith : -l≤l)]
end KS.Stability
