import KS.Stability.Estimates.ReferenceCellResidualBudget
open Set Filter MeasureTheory
namespace KS.Stability

/-- Reassemble a free-ended spectral core and its weak shoulders before charging
the first derivative of the complete clamped test. No trace condition at either
interior join enters the estimate. -/
theorem reverse_joint_core_with_shoulders (R S Q G F : ℝ → ℝ)
    {l a b u m ν W V η P γ tr : ℝ} (la : l≤a) (ab : a≤b) (bu : b≤u)
    (Qp : ∀ x,0≤Q x) (Gp : ∀ x,0≤G x) (Fp : ∀ x,0≤F x) (Wp : 0≤W) (Vp : 0≤V)
    (iR : ∀ p q,IntervalIntegrable R volume p q) (iQ : ∀ p q,IntervalIntegrable Q volume p q)
    (iG : ∀ p q,IntervalIntegrable G volume p q) (iF : ∀ p q,IntervalIntegrable F volume p q)
    (core : (∫ x in a..b,R x)+γ*(∫ x in a..b,S x)≤ -ν*(tr+(∫ x in a..b,Q x)))
    (shoulder : ∀ x,x∈Icc l a ∨ x∈Icc b u → R x≤ -m*Q x+W*G x+V*F x)
    (grad : W*(∫ x in l..u,G x)≤η*(∫ x in l..u,Q x)+P*(∫ x in l..u,F x)) :
    (∫ x in l..u,R x)+γ*(∫ x in a..b,S x)+ν*tr+
        (min ν m-η)*(∫ x in l..u,Q x) ≤ (V+P)*(∫ x in l..u,F x) := by
  let outer := fun (f : ℝ → ℝ) => (∫ x in l..a,f x)+(∫ x in b..u,f x)
  have cut (f : ℝ → ℝ) (hf : ∀ p q,IntervalIntegrable f volume p q) :
      (∫ x in l..u,f x)=(∫ x in a..b,f x)+outer f := by
    have H₁ := intervalIntegral.integral_add_adjacent_intervals (hf l a) (hf a b)
    have H₂ := intervalIntegral.integral_add_adjacent_intervals (hf l b) (hf b u)
    dsimp only [outer]; linarith
  have side (p q : ℝ) (pq : p≤q) (sub : ∀ x∈Icc p q,x∈Icc l a ∨ x∈Icc b u) :
      (∫ x in p..q,R x)≤ -m*(∫ x in p..q,Q x)+W*(∫ x in p..q,G x)+V*(∫ x in p..q,F x) := by
    have iq := (iQ p q).const_mul (-m)
    have ig := (iG p q).const_mul W
    have iff' := (iF p q).const_mul V
    have h := intervalIntegral.integral_mono_on (μ:=volume) pq (iR p q) ((iq.add ig).add iff')
      (fun x hx => shoulder x (sub x hx))
    simpa only [Pi.add_apply,intervalIntegral.integral_add iq ig,
      intervalIntegral.integral_add (iq.add ig) iff',intervalIntegral.integral_const_mul] using h
  have L := side l a la (fun _ hx => Or.inl hx)
  have U := side b u bu (fun _ hx => Or.inr hx)
  have out : outer R≤ -m*outer Q+W*outer G+V*outer F := by dsimp only [outer]; linarith only [L,U]
  have low (f : ℝ → ℝ) (hp : ∀ x,0≤f x) (hf : ∀ p q,IntervalIntegrable f volume p q) :
      outer f≤∫ x in l..u,f x := by
    rw [cut f hf]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ab (fun x _ => hp x))
  have oq : 0≤outer Q := add_nonneg (intervalIntegral.integral_nonneg la (fun x _ => Qp x))
    (intervalIntegral.integral_nonneg bu (fun x _ => Qp x))
  have cq : 0≤∫ x in a..b,Q x := intervalIntegral.integral_nonneg ab (fun x _ => Qp x)
  have both : (min ν m)*(∫ x in l..u,Q x)≤ν*(∫ x in a..b,Q x)+m*outer Q := by
    rw [cut Q iQ,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) cq)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) oq)
  rw [cut R iR]
  linarith only [core,out,both,grad,mul_le_mul_of_nonneg_left (low G Gp iG) Wp,
    mul_le_mul_of_nonneg_left (low F Fp iF) Vp]
end KS.Stability
