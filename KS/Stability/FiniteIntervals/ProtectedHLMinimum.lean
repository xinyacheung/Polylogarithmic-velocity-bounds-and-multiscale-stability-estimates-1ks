import KS.Stability.Estimates.ShallowForesightActualMinimizers
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Basic

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- The value uses only the one actual finite spatial interval. -/
noncomputable def finiteProtectedHLValue (H : ℝ → ℝ) (a b τ x : ℝ) : ℝ :=
  sInf ((shallowForesightAction H τ x) '' Icc a b)

/-- The reference value is frozen at the original birth slice. -/
noncomputable def finiteProtectedHLDeficit (H : ℝ → ℝ → ℝ)
    (a b t₀ t₁ x t : ℝ) : ℝ :=
  finiteProtectedHLValue (H t) a b (t₁-t) x-
    finiteProtectedHLValue (H t₀) a b (t₁-t₀) x

theorem finiteProtectedHLValue_eq_of_min {H : ℝ → ℝ} {a b τ x y : ℝ}
    (hy : y ∈ Icc a b)
    (hmin : ∀ z ∈ Icc a b,
      shallowForesightAction H τ x y ≤ shallowForesightAction H τ x z) :
    finiteProtectedHLValue H a b τ x=shallowForesightAction H τ x y := by
  exact (show IsLeast ((shallowForesightAction H τ x) '' Icc a b)
      (shallowForesightAction H τ x y) from
    ⟨⟨y,hy,rfl⟩,fun _ ⟨z,hz,he⟩ => he ▸ hmin z hz⟩).csInf_eq


theorem finiteProtectedHLValue_attained {H : ℝ → ℝ} {a b τ x M : ℝ}
    (hτ : 0<τ) (hM : 0≤M) (hx : x∈Icc a b)
    (hH : ∀ y∈Icc a b,∀ z∈Icc a b,|H y-H z|≤M*|y-z|) :
    ∃ y∈Icc a b,
      (∀ z∈Icc a b,shallowForesightAction H τ x y≤shallowForesightAction H τ x z) ∧
      finiteProtectedHLValue H a b τ x=shallowForesightAction H τ x y ∧
      ∀ z∈Icc a b,shallowForesightAction H τ x z≤H x → |z-x|≤2*τ*M := by
  exact let ⟨y,hy,hm,hr⟩ := finiteForesight_foot_radius hτ hM hx hH
    ⟨y,hy,hm,finiteProtectedHLValue_eq_of_min hy hm,hr⟩

theorem finiteProtectedHLValue_bounds {H : ℝ → ℝ} {a b τ x M : ℝ}
    (hτ : 0<τ) (hM : 0≤M) (hx : x∈Icc a b)
    (hH : ∀ y∈Icc a b,∀ z∈Icc a b,|H y-H z|≤M*|y-z|) :
    H x-τ*M^2/2≤finiteProtectedHLValue H a b τ x ∧
      finiteProtectedHLValue H a b τ x≤H x := by
  obtain ⟨y,hy,hm,he,_⟩ := finiteProtectedHLValue_attained hτ hM hx hH
  refine ⟨?_,he.trans_le (by simpa [shallowForesightAction] using hm x hx)⟩
  rw [he]
  have hl := (neg_le_abs (H y-H x)).trans (hH y hy x hx)
  have hq := sq_nonneg (|y-x|-τ*M)
  have heq : |y-x|^2=(x-y)^2 := by rw [sq_abs]; ring
  have hd : (x-y)^2/(2*τ)*(2*τ)=(x-y)^2 := div_mul_cancel₀ _ (by positivity)
  change H x-τ*M^2/2 ≤ H y+(x-y)^2/(2*τ)
  apply (mul_le_mul_iff_right₀ hτ).mp
  nlinarith only [mul_le_mul_of_nonneg_right hl hτ.le,hq,heq,hd]


/-- Every genuine finite minimizer is interior and has its actual slope.
The initial coarse lock uses the same finite interval, not an extension. -/
theorem finiteProtectedHL_minimizer_lock {H U : ℝ → ℝ} {a b τ x y M : ℝ}
    (hτ : 0<τ) (hM : 0≤M) (hx : x∈Ioo (a+2*τ*M) (b-2*τ*M))
    (hH : ∀ z∈Icc a b,∀ w∈Icc a b,|H z-H w|≤M*|z-w|)
    (hD : ∀ z∈Ioo a b,HasDerivAt H (U z) z)
    (hU : ∀ z∈Ioo a b,|U z|≤M)
    (hy : y∈Icc a b)
    (hm : ∀ z∈Icc a b,shallowForesightAction H τ x y≤shallowForesightAction H τ x z) :
    y∈Ioo a b ∧ U y=(x-y)/τ ∧ |y-x|≤τ*M := by
  have hn : 0≤2*τ*M := by positivity
  have hxI : x∈Icc a b := ⟨by linarith only [hx.1,hn],by linarith only [hx.2,hn]⟩
  obtain ⟨_,_,_,hr⟩ := finiteForesight_foot_radius hτ hM hxI hH
  have hyx := abs_le.mp (hr y hy (by simpa [shallowForesightAction] using hm x hxI))
  have hyI : y∈Ioo a b := ⟨by linarith only [hx.1,hyx.1],by linarith only [hx.2,hyx.2]⟩
  have hloc : IsLocalMin (shallowForesightAction H τ x) y :=
    (show IsMinOn (shallowForesightAction H τ x) (Icc a b) y from hm).isLocalMin
      (Icc_mem_nhds hyI.1 hyI.2)
  have hz := hloc.hasDerivAt_eq_zero ((hD y hyI).add
    ((((hasDerivAt_const y x).sub (hasDerivAt_id y)).pow 2).div_const (2*τ)))
  have he : U y=(x-y)/τ := by
    change U y+(2*(x-y)^(2-1)*(0-1))/(2*τ)=0 at hz
    norm_num at hz
    field_simp [hτ.ne'] at hz ⊢
    nlinarith only [hz]
  refine ⟨hyI,he,?_⟩
  have hb := hU y hyI
  rw [he,abs_div,abs_of_pos hτ] at hb
  simpa only [abs_sub_comm,mul_comm] using (div_le_iff₀ hτ).mp hb


end KS.Stability
