import KS.Stability.Reverse.JointLocalMarkerSpeedCap
import KS.Stability.FiniteIntervals.ProtectedHLTime
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability

/-- At every differentiability time of the true diagonal finite action
its derivative is the true linear error of any actual interior minimizer.
The remaining age is h+T-t; the Burgers kinetic term cancels exactly. -/
theorem reverse_joint_local_age_action (H U e : ℝ→ℝ→ℝ)
    {a b h T t X f : ℝ} (age : 0<h+T-t) (hi : f∈Ioo a b)
    (hx : HasDerivAt (H t) (U t f) f)
    (ht : HasDerivAt (fun s => H s f) (e t f-(U t f)^2/2) t)
    (cont : ∀ᶠ s in 𝓝 t,ContinuousOn (H s) (Icc a b))
    (best : ∀ z∈Icc a b,shallowForesightAction (H t) (h+T-t) X f≤shallowForesightAction (H t) (h+T-t) X z) :
    let F := fun s => finiteProtectedHLValue (H s) a b (h+T-s) X
    DifferentiableAt ℝ F t → deriv F t=e t f := by
  intro F df
  let J := fun s => shallowForesightAction (H s) (h+T-s) X f
  have fm : f∈Icc a b := ⟨hi.1.le,hi.2.le⟩
  have active : F t=J t := finiteProtectedHLValue_eq_of_min fm best
  have minX : IsLocalMin (shallowForesightAction (H t) (h+T-t) X) f := by
    filter_upwards [Ioo_mem_nhds hi.1 hi.2] with z hz using best z ⟨hz.1.le,hz.2.le⟩
  have dx := ((hasDerivAt_id f).const_sub X).pow 2
  have eqx := minX.hasDerivAt_eq_zero (hx.fun_add (dx.div_const (2*(h+T-t))))
  have vel : U t f=(X-f)/(h+T-t) := by
    dsimp only [id] at eqx
    field_simp [age.ne'] at eqx ⊢
    norm_num at eqx; linarith only [eqx]
  have low (s : ℝ) (cs : ContinuousOn (H s) (Icc a b)) : F s≤J s := by
    have hc : ContinuousOn (shallowForesightAction (H s) (h+T-s) X) (Icc a b) :=
      cs.add (((continuous_const.sub continuous_id).pow 2).div_const _).continuousOn
    exact csInf_le (isCompact_Icc.image_of_continuousOn hc).bddBelow ⟨f,fm,rfl⟩
  have minT : IsLocalMin (fun s => J s-F s) t := by
    filter_upwards [cont] with s cs
    change J t-F t≤J s-F s
    rw [active,sub_self]; exact sub_nonneg.mpr (low s cs)
  have pay := ((hasDerivAt_const t ((X-f)^2)).div (((hasDerivAt_id t).const_sub (h+T)).const_mul 2)
    (show 2*(h+T-t)≠0 by positivity))
  have dj : HasDerivAt J (e t f) t := by
    convert ht.fun_add pay using 1
    · funext z; dsimp only [J,shallowForesightAction,Pi.div_apply,id]
    · dsimp only [id]; rw [vel]; field_simp [age.ne']; ring
  exact (sub_eq_zero.mp (minT.hasDerivAt_eq_zero (dj.fun_sub df.hasDerivAt))).symm

end KS.Stability




