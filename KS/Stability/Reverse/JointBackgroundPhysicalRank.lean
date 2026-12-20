import KS.Stability.Reverse.JointNormalizedCoreForm
open Set MeasureTheory
namespace KS.Stability

/-- Return the unweighted background Schur form to physical variables
without changing the real cutoff test. Both the 1/(4a) coefficient and
the true physical derivative S' come from the same spatial Jacobian. -/
theorem reverse_joint_background_physical_rank (Φ g : ℝ→ℝ) (cf : ContDiff ℝ 1 Φ)
    {k ξ m γ : ℝ} (kp : 0<k) :
    let S := fun x => m+k^3*Φ (k*(x-ξ))
    let f := fun y => g (ξ+k⁻¹*y)
    γ*(∫ y,(deriv (deriv f) y)^2)≤(∫ y,(deriv (deriv f) y)^2)+
      (∫ y,deriv Φ y*(f y)^2)/2+(∫ y,deriv Φ y*f y)^2/4 →
    γ*(∫ x,(deriv (deriv g) x)^2)≤(∫ x,(deriv (deriv g) x)^2)+
      (∫ x,deriv S x*(g x)^2)/2+(∫ x,deriv S x*g x)^2/(4*k^3) := by
  intro S f schur
  let loc := fun y : ℝ => ξ+k⁻¹*y
  have inv (y : ℝ) : k*(loc y-ξ)=y := by dsimp [loc]; field_simp; ring
  have coord (F : ℝ → ℝ) (z : ℝ) : deriv (fun s => F (loc s)) z=k⁻¹*deriv F (loc z) := by
    change deriv (fun s => (fun t => F (ξ+t)) (k⁻¹*s)) z=_
    rw [deriv_comp_mul_left (k⁻¹) (fun t => F (ξ+t)) z,deriv_comp_const_add]; rfl
  have d₁ : deriv f=fun z => k⁻¹*deriv g (loc z) := funext (coord g)
  have d₂ : deriv (deriv f)=fun z => k⁻¹*(k⁻¹*deriv (deriv g) (loc z)) := by
    rw [d₁]; funext z; rw [deriv_const_mul_field,coord]
  have changeVar (F : ℝ→ℝ) : (∫ y,F (loc y))=k*(∫ x,F x) := by
    change (∫ y,(fun x => F (ξ+x)) (k⁻¹*y))=_
    rw [Measure.integral_comp_inv_mul_left (fun x => F (ξ+x)) k,abs_of_pos kp,integral_add_left_eq_self,smul_eq_mul]
  have dS (x : ℝ) : deriv S x=k^4*deriv Φ (k*(x-ξ)) := by
    have d : HasDerivAt (fun y : ℝ => k*(y-ξ)) k x := by simpa using ((hasDerivAt_id x).sub_const ξ).const_mul k
    have h := ((((cf.differentiable (by decide) _).hasDerivAt.comp x d).const_mul (k^3)).const_add m).deriv
    exact h.trans (by ring)
  have e (y : ℝ) : (deriv (deriv f) y)^2=(k⁻¹)^4*(deriv (deriv g) (loc y))^2 := by rw [d₂]; ring
  have b : k^3*(∫ y,(deriv (deriv f) y)^2)=∫ x,(deriv (deriv g) x)^2 := by
    simp_rw [e]; rw [integral_const_mul,changeVar (fun x => (deriv (deriv g) x)^2)]
    field_simp
  have p (F : ℝ→ℝ) : k^3*(∫ y,deriv Φ y*F (loc y))=∫ x,deriv S x*F x := by
    have id (y : ℝ) : deriv S (loc y)*F (loc y)=k^4*(deriv Φ y*F (loc y)) := by rw [dS,inv]; ring
    have tr := changeVar (fun x => deriv S x*F x)
    simp_rw [id] at tr
    rw [integral_const_mul] at tr
    apply mul_left_cancel₀ kp.ne'
    nlinarith only [tr]
  rw [←b,←p (fun x => (g x)^2),←p g]
  dsimp only [f,loc] at *
  have pay := mul_le_mul_of_nonneg_left schur (pow_nonneg kp.le 3)
  field_simp [kp.ne'] at pay ⊢
  nlinarith only [mul_le_mul_of_nonneg_right pay (pow_nonneg kp.le 3),pay]
end KS.Stability
