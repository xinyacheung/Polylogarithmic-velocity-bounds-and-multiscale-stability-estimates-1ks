import KS.Stability.Reverse.JointPureWeakJet
import KS.Stability.Reverse.PhysicalZeroJet
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Undo the smooth gauge on a model cell without assuming a classical
second derivative of the clamped trajectory. The exact free traces,
absolute continuity and local squared curvature pass to that cell. -/
theorem reverse_joint_pure_test_regularity (b Y : ℝ → ℝ) (l u : ℝ) (lu : l≤u)
    (hb : ContDiff ℝ 2 b) (hY : ContDiff ℝ 1 Y)
    (hDa : AbsolutelyContinuousOnInterval (deriv Y) l u)
    (hD : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x)
    (hQ : MemLp (deriv (deriv Y)) 2 volume) :
    let F := fun x => Real.exp (b x)*Y x
    ContDiff ℝ 1 F ∧ AbsolutelyContinuousOnInterval F l u ∧
      AbsolutelyContinuousOnInterval (deriv F) l u ∧
      IntervalIntegrable (deriv (deriv F)) volume l u ∧
      IntervalIntegrable (fun x => (deriv (deriv F) x)^2) volume l u ∧
      (∀ x,Y x=0 → F x=0) ∧ (∀ x,Y x=0 → deriv Y x=0 → deriv F x=0) := by
  intro F
  let E := fun x => Real.exp (b x)
  let a := deriv b
  let DD := deriv (deriv Y)
  let L := fun x => E x*((a x)^2*Y x+(2*a x*deriv Y x+deriv a x*Y x))
  have db := hb.differentiable (by decide)
  have dy := hY.differentiable (by decide)
  have ca : ContDiff ℝ 1 a := hb.deriv'
  have ce : ContDiff ℝ 1 E := hb.exp.of_le (by decide)
  have cf : ContDiff ℝ 1 F := ce.mul hY
  have E₁ : deriv F=fun x => E x*(deriv Y x+a x*Y x) := by
    funext x
    simpa only [one_mul] using (derivative_exp_weight_mul (s:=1) (db x).hasDerivAt (dy x).hasDerivAt).deriv
  have Lc : Continuous L := ce.continuous.mul (((ca.continuous.pow 2).mul hY.continuous).add
    (((continuous_const.mul ca.continuous).mul (hY.continuous_deriv_one)).add ((ca.continuous_deriv_one).mul hY.continuous)))
  have E₂ : (fun x => DD x*E x+L x)=ᵐ[volume] deriv (deriv F) := by
    filter_upwards [hD] with x hx
    have H := (derivative2_exp_weight_mul 1 x db dy (hb.differentiable_deriv_two x) hx).deriv
    simp only [one_mul,one_pow] at H
    rw [H]
    dsimp only [E,DD,L,a]
    ring
  have ia : IntervalIntegrable DD volume l u := (intervalIntegrable_iff_integrableOn_Ioc_of_le lu).2
    ((hQ.restrict (Ioc l u)).integrable (by norm_num))
  have ib : IntervalIntegrable (fun x => (DD x)^2) volume l u := hQ.integrable_sq.intervalIntegrable
  have I := (ia.mul_continuousOn ce.continuous.continuousOn).add (Lc.intervalIntegrable l u)
  have IQ := ((ib.mul_continuousOn (ce.continuous.pow 2).continuousOn).add
    (ia.mul_continuousOn (((continuous_const (y:=(2:ℝ))).mul ce.continuous).mul Lc).continuousOn)).add
        ((Lc.pow 2).intervalIntegrable l u)
  refine ⟨cf,cf.contDiffOn.absolutelyContinuousOnInterval,?_,I.congr_ae (ae_restrict_of_ae E₂),?_,?_,?_⟩
  · rw [E₁]
    exact ce.contDiffOn.absolutelyContinuousOnInterval.mul
      (hDa.add (ca.contDiffOn.absolutelyContinuousOnInterval.mul hY.contDiffOn.absolutelyContinuousOnInterval))
  · apply IQ.congr_ae
    filter_upwards [ae_restrict_of_ae (s:=uIoc l u) E₂] with x e
    change (DD x)^2*(E x)^2+DD x*(2*E x*L x)+(L x)^2=(deriv (deriv F) x)^2
    rw [←e]
    ring
  · intro x hx
    simp [F,hx]
  · intro x hx hd
    simp [E₁,hx,hd]

end KS.Stability

