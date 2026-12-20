import KS.Stability.Reverse.JointNormalizedStaticForm
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Admissibility of the rescaled free-affine test for the normalized static form.
Absolute continuity of the weak slope is obtained by its integral primitive. -/
theorem reverse_joint_normalized_free_test (F : ℝ → ℝ) (k ξ : ℝ) (kp : 0<k)
    (cf : ContDiff ℝ 1 F) (ac : ∀ s t,AbsolutelyContinuousOnInterval (deriv F) s t)
    (iq : Integrable (fun x => (deriv (deriv F) x)^2)) :
    let loc := fun z : ℝ => ξ+k⁻¹*z
    let G := fun z => F (loc z)
    ContDiff ℝ 1 G ∧ (∀ s t,AbsolutelyContinuousOnInterval (deriv G) s t) ∧
      Integrable (fun x => (deriv (deriv G) x)^2) := by
  intro loc G
  have coord (f : ℝ → ℝ) (z : ℝ) : deriv (fun s => f (loc s)) z=k⁻¹*deriv f (loc z) := by
    change deriv (fun s => (fun t => f (ξ+t)) (k⁻¹*s)) z=_
    rw [deriv_comp_mul_left (k⁻¹) (fun t => f (ξ+t)) z,deriv_comp_const_add]; rfl
  have d₁ : deriv G=fun z => k⁻¹*deriv F (loc z) := funext (coord F)
  have d₂ : deriv (deriv G)=fun z => k⁻¹*(k⁻¹*deriv (deriv F) (loc z)) := by
    rw [d₁]; funext z; rw [deriv_const_mul_field,coord]
  have c : ContDiff ℝ 1 G := cf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  refine ⟨c,?_,?_⟩
  · intro s t
    let q := fun z => deriv (deriv F) (loc z)
    have I : IntervalIntegrable q volume s t := by
      have U := ((ac (loc s) (loc t)).intervalIntegrable_deriv.comp_add_left ξ).comp_mul_left (c:=k⁻¹)
      have es (a : ℝ) : (loc a-ξ)/k⁻¹=a := by dsimp [loc]; field_simp; ring
      simpa only [es] using U
    have eq (z : ℝ) : (∫ x in s..z,q x)=k*(deriv F (loc z)-deriv F (loc s)) := by
      dsimp only [q,loc]
      rw [intervalIntegral.integral_comp_add_mul _ (inv_ne_zero kp.ne') ξ,inv_inv,smul_eq_mul,(ac (loc s) (loc z)).integral_deriv_eq_sub]
    have abs := I.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc : s∈uIcc s t)
    have deq : deriv G=fun z => k⁻¹*deriv F (loc s)+(k⁻¹)^2*(∫ x in s..z,q x) := by
      rw [d₁]; funext z; rw [eq]; field_simp; ring
    rw [deq]
    exact ((LipschitzWith.const (α:=ℝ) (k⁻¹*deriv F (loc s))).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (((LipschitzWith.const (α:=ℝ) ((k⁻¹)^2)).lipschitzOnWith.absolutelyContinuousOnInterval).fun_mul abs)
  · have j := integrable_comp_mul_left_iff (fun z => (deriv (deriv F) (ξ+z))^2) (inv_ne_zero kp.ne')
    have I := j.2 (iq.comp_add_left ξ)
    have E : (fun x => (deriv (deriv G) x)^2)=fun x => (k⁻¹)^4*(deriv (deriv F) (loc x))^2 := by
      funext x; rw [d₂]; ring
    rw [E]
    exact I.const_mul _
end KS.Stability
