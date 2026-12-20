import KS.Stability.Reverse.JointCoreWithShoulders
open Set Filter MeasureTheory
namespace KS.Stability

/-- Only the shoulders pay the weak-gauge price. Their first-derivative charge
may use the clamped cell interpolation while the actual core square stays intact. -/
theorem reverse_joint_outer_square_budget (S Q G F : ℝ → ℝ) {l a b u V W : ℝ}
    (la : l≤a) (ab : a≤b) (bu : b≤u) (vp : 0≤V) (wp : 0≤W)
    (Qp : ∀ x,0≤Q x) (Gp : ∀ x,0≤G x) (Fp : ∀ x,0≤F x)
    (iS : ∀ p q,IntervalIntegrable S volume p q) (iQ : ∀ p q,IntervalIntegrable Q volume p q)
    (iG : ∀ p q,IntervalIntegrable G volume p q) (iF : ∀ p q,IntervalIntegrable F volume p q)
    (cap : ∀ᵐ x ∂volume,x∈Icc l a ∨ x∈Icc b u → S x≤6*Q x+V*F x+W*G x) :
    (∫ x in l..u,S x)-(∫ x in a..b,S x)≤
      6*(∫ x in l..u,Q x)+V*(∫ x in l..u,F x)+W*(∫ x in l..u,G x) := by
  let outer := fun (f : ℝ → ℝ) => (∫ x in l..a,f x)+(∫ x in b..u,f x)
  have cut (f : ℝ → ℝ) (hf : ∀ p q,IntervalIntegrable f volume p q) :
      (∫ x in l..u,f x)=(∫ x in a..b,f x)+outer f := by
    have H₁ := intervalIntegral.integral_add_adjacent_intervals (hf l a) (hf a b)
    have H₂ := intervalIntegral.integral_add_adjacent_intervals (hf l b) (hf b u)
    dsimp only [outer]; linarith
  have side (p q : ℝ) (pq : p≤q) (sub : ∀ x∈Ioc p q,x∈Icc l a ∨ x∈Icc b u) :
      (∫ x in p..q,S x)≤6*(∫ x in p..q,Q x)+V*(∫ x in p..q,F x)+W*(∫ x in p..q,G x) := by
    have iq := (iQ p q).const_mul 6
    have iff' := (iF p q).const_mul V
    have ig := (iG p q).const_mul W
    have h : (∫ x in p..q,S x)≤∫ x in p..q,6*Q x+V*F x+W*G x := by
      rw [intervalIntegral.integral_of_le pq,intervalIntegral.integral_of_le pq]
      apply integral_mono_ae (iS p q).1 (((iq.add iff').add ig).1)
      change ∀ᵐ x ∂volume.restrict (Ioc p q),S x≤6*Q x+V*F x+W*G x
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [cap] with x hx h; exact hx (sub x h)
    simpa only [Pi.add_apply,intervalIntegral.integral_add iq iff',
      intervalIntegral.integral_add (iq.add iff') ig,intervalIntegral.integral_const_mul] using h
  have L := side l a la (fun _ hx => Or.inl (mem_Icc_of_Ioc hx))
  have U := side b u bu (fun _ hx => Or.inr (mem_Icc_of_Ioc hx))
  have out : outer S≤6*outer Q+V*outer F+W*outer G := by dsimp only [outer]; linarith only [L,U]
  have low (f : ℝ → ℝ) (hp : ∀ x,0≤f x) (hf : ∀ p q,IntervalIntegrable f volume p q) :
      outer f≤∫ x in l..u,f x := by
    rw [cut f hf]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ab (fun x _ => hp x))
  rw [cut S iS]
  linarith only [out,low Q Qp iQ,mul_le_mul_of_nonneg_left (low G Gp iG) wp,mul_le_mul_of_nonneg_left (low F Fp iF) vp]
end KS.Stability
