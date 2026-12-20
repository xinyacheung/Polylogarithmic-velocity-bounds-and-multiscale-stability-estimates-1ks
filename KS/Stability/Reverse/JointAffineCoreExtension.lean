import KS.Stability.Reverse.JointPureTestRegularity
import KS.Stability.Estimates.AccumulatedRateGronwall
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Full-line affine-tail extension of a clamped-trajectory test restricted to a model core.
Both free endpoint jets are inherited. Its global curvature is precisely the core curvature. -/
theorem reverse_joint_affine_core_extension (F : ℝ → ℝ) {l u : ℝ} (lu : l≤u)
    (cf : ContDiff ℝ 1 F) (ac : AbsolutelyContinuousOnInterval (deriv F) l u)
    (iq : IntervalIntegrable (fun x => (deriv (deriv F) x)^2) volume l u) :
    ∃ G : ℝ → ℝ,ContDiff ℝ 1 G ∧ (∀ s t,AbsolutelyContinuousOnInterval (deriv G) s t) ∧
      EqOn G F (Icc l u) ∧ EqOn (deriv G) (deriv F) (Icc l u) ∧
      deriv (deriv G)=ᵐ[volume] (Ioc l u).indicator (deriv (deriv F)) ∧
      Integrable (fun x => (deriv (deriv G) x)^2) ∧
      (∫ x,(deriv (deriv G) x)^2)=∫ x in l..u,(deriv (deriv F) x)^2 := by
  let q := (Ioc l u).indicator (deriv (deriv F))
  have hi : Integrable q := (integrable_indicator_iff measurableSet_Ioc).2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le lu).1 ac.intervalIntegrable_deriv)
  let D := fun x => deriv F l+∫ y in l..x,q y
  let G := fun x => F l+∫ y in l..x,D y
  have cd : Continuous D := continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) l)
  have eg (x : ℝ) : HasDerivAt G (D x) x := (intervalIntegral.integral_hasDerivAt_right
    (cd.intervalIntegrable l x) (cd.stronglyMeasurableAtFilter _ _) cd.continuousAt).const_add (F l)
  have dg : deriv G=D := funext (fun x => (eg x).deriv)
  have cg : ContDiff ℝ 1 G := contDiff_one_iff_deriv.2 ⟨fun x => (eg x).differentiableAt,dg ▸ cd⟩
  have ad (s t : ℝ) : AbsolutelyContinuousOnInterval D s t := by
    have I : IntervalIntegrable q volume s t := hi.intervalIntegrable
    have U := I.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc : s∈uIcc s t)
    have deq : D=fun x => (deriv F l+∫ y in l..s,q y)+∫ y in s..x,q y := by
      funext x; dsimp only [D]; rw [add_assoc,intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable]
    rw [deq]
    exact ((LipschitzWith.const (α:=ℝ) (deriv F l+∫ y in l..s,q y)).lipschitzOnWith.absolutelyContinuousOnInterval).add U
  have hd (x : ℝ) (hx : x∈Icc l u) : D x=deriv F x := by
    have ax := ac.mono (show uIcc l x⊆uIcc l u by rw [uIcc_of_le hx.1,uIcc_of_le lu]; exact Icc_subset_Icc_right hx.2)
    have Q : (∫ y in l..x,q y)=∫ y in l..x,deriv (deriv F) y := by
      rw [intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le hx.1]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y hy; exact indicator_of_mem (show y∈Ioc l u from ⟨hy.1,hy.2.trans hx.2⟩) _
    dsimp only [D]
    rw [Q,ax.integral_deriv_eq_sub]; ring
  have vals : EqOn G F (Icc l u) := by
    intro x hx
    dsimp only [G]
    have I := intervalIntegral.integral_congr (μ:=volume) (a:=l) (b:=x)
      (fun y hy => hd y (by rw [uIcc_of_le hx.1] at hy; exact ⟨hy.1,hy.2.trans hx.2⟩))
    rw [I,intervalIntegral.integral_deriv_eq_sub (fun y _ => cf.differentiable (by decide) y) (cf.continuous_deriv_one.intervalIntegrable l x)]
    ring
  have D₂ : deriv D=ᵐ[volume] q := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hi.locallyIntegrable] with x hx
    exact ((hx l).const_add (deriv F l)).deriv
  have sqe : (fun x => (deriv D x)^2)=ᵐ[volume] (Ioc l u).indicator (fun x => (deriv (deriv F) x)^2) := by
    filter_upwards [D₂] with x hx
    rw [hx]; by_cases ex : x∈Ioc l u <;> simp [q,ex]
  have i₂ : Integrable ((Ioc l u).indicator (fun x => (deriv (deriv F) x)^2)) :=
    (integrable_indicator_iff measurableSet_Ioc).2 ((intervalIntegrable_iff_integrableOn_Ioc_of_le lu).1 iq)
  refine ⟨G,cg,by simpa only [dg] using ad,vals,by rw [dg]; exact fun x hx => hd x hx,by simpa only [dg] using D₂,?_,?_⟩
  · rw [dg]; exact i₂.congr sqe.symm
  · rw [dg,integral_congr_ae sqe,integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le lu]
end KS.Stability
