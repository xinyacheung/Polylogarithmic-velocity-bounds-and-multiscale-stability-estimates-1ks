import KS.Stability.Estimates.ReferenceCoreTraceReserve
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KS.Stability

/-- On a long comparison core the pointwise price uses the actual
distance to the free trace, rather than the length of the core. -/
theorem reverse_joint_core_distance_traces (P : ℝ → ℝ) {l u ξ : ℝ}
    (hξ : ξ∈Icc l u) (hP : AbsolutelyContinuousOnInterval P l u)
    (hD : AbsolutelyContinuousOnInterval (deriv P) l u)
    (hQ : IntervalIntegrable (fun x => (deriv (deriv P) x)^2) volume l u) :
    let E := ∫ x in l..u,(deriv (deriv P) x)^2
    ∀ x∈Icc l u,(deriv P x)^2≤2*(deriv P ξ)^2+2*|x-ξ| *E ∧
      (P x)^2≤3*(P ξ)^2+6*|x-ξ|^2*(deriv P ξ)^2+6*|x-ξ|^3*E := by
  intro E x hx
  let a := min x ξ
  let b := max x ξ
  have ha : l≤a := le_min hx.1 hξ.1
  have hb : b≤u := max_le hx.2 hξ.2
  have ab : a≤b := (min_le_left x ξ).trans (le_max_left x ξ)
  have sub : uIcc a b ⊆ uIcc l u := by
    rw [uIcc_of_le ab,uIcc_of_le (hξ.1.trans hξ.2)]
    exact Icc_subset_Icc ha hb
  have pts := reference_core_free_trace P (show ξ∈Icc a b from ⟨min_le_right ..,le_max_right ..⟩)
    (hP.mono sub) (hD.mono sub) (hQ.mono_set sub) x ⟨min_le_left ..,le_max_left ..⟩
  have len : b-a=|x-ξ| := by
    by_cases h : x≤ξ
    · simp [a,b,min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    · simp [a,b,min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h),abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
  have e : (∫ y in a..b,(deriv (deriv P) y)^2)≤E :=
    intervalIntegral.integral_mono_interval ha ab hb (.of_forall fun _ => sq_nonneg _) hQ
  change (deriv P x)^2≤2*(deriv P ξ)^2+2*(b-a)*(∫ y in a..b,(deriv (deriv P) y)^2) ∧ (P x)^2≤3*(P ξ)^2+6*(b-a)^2*(deriv P ξ)^2+6*(b-a)^3*(∫ y in a..b,(deriv (deriv P) y)^2) at pts
  rw [len] at pts
  exact ⟨pts.1.trans (add_le_add_right (mul_le_mul_of_nonneg_left e (show 0≤2*|x-ξ| by positivity)) _),
    pts.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left e (show 0≤6*|x-ξ|^3 by positivity)) _)⟩
end KS.Stability
