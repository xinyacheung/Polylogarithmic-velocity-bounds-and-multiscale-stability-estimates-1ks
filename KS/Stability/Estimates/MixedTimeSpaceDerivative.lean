import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter MeasureTheory
open scoped Topology

namespace KS.Stability

/-- A pointwise time equation gains the time equation for the spatial
derivative once the spatial derivative of its right hand side is
jointly continuous. The argument works on a positive open time window. -/
theorem hasDerivAt_spaceDeriv_of_time_equation
    (F R Rx : ℝ → ℝ → ℂ) {a b t x : ℝ} (ht : t ∈ Ioo a b)
    (hR : ContinuousOn (Function.uncurry R) (Ioo a b ×ˢ (univ : Set ℝ)))
    (hRx : ContinuousOn (Function.uncurry Rx) (Ioo a b ×ˢ (univ : Set ℝ)))
    (hF : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun τ => F τ y) (R s y) s)
    (hFx : ∀ s ∈ Ioo a b, Differentiable ℝ (F s))
    (hR' : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (R s) (Rx s y) y) :
    HasDerivAt (fun s => deriv (F s) x) (Rx t x) t := by
  have slice (G : ℝ → ℝ → ℂ)
      (hG : ContinuousOn (Function.uncurry G) (Ioo a b ×ˢ (univ : Set ℝ))) (y : ℝ) :
      ContinuousOn (fun s => G s y) (Ioo a b) :=
    hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,mem_univ _⟩)
  have he : (fun s => deriv (F s) x) =ᶠ[𝓝 t]
      fun s => deriv (F t) x + ∫ τ in t..s, Rx τ x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hu : uIcc t s ⊆ Ioo a b := by
      intro τ hτ
      rw [uIcc] at hτ
      exact ⟨(lt_min ht.1 hs.1).trans_le hτ.1,hτ.2.trans_lt (max_lt ht.2 hs.2)⟩
    have H (y : ℝ) : ∫ τ in t..s, R τ y = F s y-F t y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ => hF τ (hu hτ) y) (((slice R hR y).mono hu).intervalIntegrable)
    have hRect : uIcc t s ×ˢ Icc (x-1) (x+1) ⊆ Ioo a b ×ˢ (univ : Set ℝ) :=
      fun z hz => ⟨hu hz.1,mem_univ _⟩
    obtain ⟨M,hM⟩ := (isCompact_uIcc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hRx.mono hRect)
    have hRint (y : ℝ) : IntervalIntegrable (fun τ => R τ y) volume t s :=
      ((slice R hR y).mono hu).intervalIntegrable
    have hRxint : IntervalIntegrable (fun τ => Rx τ x) volume t s :=
      ((slice Rx hRx x).mono hu).intervalIntegrable
    have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := t) (b := s) (F := fun y τ => R τ y) (F' := fun y τ => Rx τ y)
      (x₀ := x) (s := Ioo (x-1) (x+1)) (bound := fun _ => M)
      (Ioo_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_one _))
      (Eventually.of_forall fun y => (intervalIntegrable_iff.mp (hRint y)).aestronglyMeasurable)
      (hRint x) (intervalIntegrable_iff.mp hRxint).aestronglyMeasurable
      (Eventually.of_forall fun τ hτ y hy => hM (τ,y)
        ⟨uIoc_subset_uIcc hτ, Ioo_subset_Icc_self hy⟩)
      (intervalIntegrable_const)
      (Eventually.of_forall fun τ hτ y _ => hR' τ (hu (uIoc_subset_uIcc hτ)) y)).2
    have hdx : HasDerivAt (fun y => F s y-F t y) (∫ τ in t..s, Rx τ x) x :=
      hd.congr_of_eventuallyEq (Eventually.of_forall fun y => (H y).symm)
    have eq := hdx.deriv.symm.trans (((hFx s hs x).hasDerivAt.fun_sub
      (hFx t ht x).hasDerivAt).deriv)
    linear_combination eq.symm
  have hC := slice Rx hRx x
  have hn := Ioo_mem_nhds ht.1 ht.2
  have hder := intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable (fun τ => Rx τ x) volume t t by simp)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hC t ht) (hC.continuousAt hn)
  exact (hder.const_add _).congr_of_eventuallyEq he


end KS.Stability
