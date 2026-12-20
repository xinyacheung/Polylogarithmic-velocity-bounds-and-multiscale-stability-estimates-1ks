import KS.Stability.Estimates.EnergyTimeAverages
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
open Set Filter MeasureTheory
open scoped Topology InnerProduct
namespace KS.Stability
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem time_translation_ae (F : Lp E 2 (volume : Measure ℝ)) (a : ℝ) :
    timeTranslation F a =ᵐ[(volume : Measure ℝ)] fun r => F (r+a) :=
  Lp.coeFn_compMeasurePreserving _ _

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem shift_square_integrable (F : Lp E 2 (volume : Measure ℝ)) (k : ℝ) :
    Integrable (fun p : ℝ × ℝ => ‖F (p.2+p.1)‖^2) (((volume : Measure ℝ).restrict (Ioc 0 k)).prod volume) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 k)
  let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have H := (Lp.stronglyMeasurable F).comp_measurable (measurable_snd.add measurable_fst)
  apply (integrable_prod_iff ((H.norm.pow 2).aestronglyMeasurable)).mpr
  refine ⟨Eventually.of_forall fun a => ?_,?_⟩
  · have h := (Lp.memLp (timeTranslation F a)).norm.integrable_sq
    apply h.congr
    filter_upwards [time_translation_ae F a] with r hr
    rw [hr]; rfl
  · have he (a : ℝ) : (∫ r : ℝ, ‖‖F (r+a)‖^2‖)=∫ r : ℝ, ‖F r‖^2 := by
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      exact integral_add_right_eq_self (fun r : ℝ => ‖F r‖^2) a
    change Integrable (fun a : ℝ => ∫ r : ℝ, ‖‖F (r+a)‖^2‖) μ
    simp_rw [he]; exact integrable_const _

omit [CompleteSpace E] in
theorem shift_pair_integrable (F G : Lp E 2 (volume : Measure ℝ)) (k : ℝ) :
    Integrable (fun p : ℝ × ℝ => inner ℝ (F (p.2+p.1)) (G p.2)) (((volume : Measure ℝ).restrict (Ioc 0 k)).prod volume) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 k)
  let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have Gsq := (Lp.memLp G).norm.integrable_sq
  have HG : Integrable (fun p : ℝ × ℝ => ‖G p.2‖^2) (μ.prod volume) := by
    apply (integrable_prod_iff ((((Lp.stronglyMeasurable G).comp_measurable measurable_snd).norm.pow 2).aestronglyMeasurable)).mpr
    refine ⟨Eventually.of_forall fun _ => Gsq,?_⟩
    exact integrable_const (μ := μ) (∫ y : ℝ, ‖‖G y‖^2‖)
  have H := (Lp.stronglyMeasurable F).comp_measurable (measurable_snd.add measurable_fst)
  apply ((shift_square_integrable F k).add HG).mono'
    ((H.inner ((Lp.stronglyMeasurable G).comp_measurable measurable_snd)).aestronglyMeasurable)
  apply Eventually.of_forall; intro p
  refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
  change ‖F (p.2+p.1)‖*‖G p.2‖ ≤ ‖F (p.2+p.1)‖^2+‖G p.2‖^2
  nlinarith only [sq_nonneg (‖F (p.2+p.1)‖-‖G p.2‖),sq_nonneg ‖F (p.2+p.1)‖,sq_nonneg ‖G p.2‖]

end KS.Stability
