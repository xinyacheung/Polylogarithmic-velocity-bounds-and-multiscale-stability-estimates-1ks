import KS.Stability.JointWalls.ProtectedMoment
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem macro_flank_signed_price_integral {Y S C p : ℝ→ℝ} {l w K : ℝ}
    (N : MemLp Y 2 volume) (off : ∀ x,x∉Ioo l (l+w) → Y x=0)
    {k : ℝ≥0} (lip : LipschitzWith k C) (eq : EqOn C S (Ioo l (l+w)))
    (ip : Integrable (fun x=>p x*(Y x)^2))
    (cap : ∀ᵐ x ∂volume,x∈Ioo l (l+w) → 513*(S x)^4+34*(deriv S x)^2+4+p x≤K) :
    513*(∫ x,((S x)^2*Y x)^2)+34*(∫ x,(deriv S x*Y x)^2)+4*(∫ x,(Y x)^2)+
      (∫ x,p x*(Y x)^2)≤K*(∫ x,(Y x)^2) := by
  obtain ⟨B,hB⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc l (l+w)) (lip.continuous.pow 4).continuousOn
  have I₄ := (joint_wall_protected_moment N (lip.continuous.pow 4).measurable off
    (fun x hx=>hB x (mem_Icc_of_Ioo hx))).1
  have I₂ := (joint_wall_protected_moment N ((measurable_deriv C).pow_const 2) off
    (C:=((k:ℝ)^2)) (fun x _=>by
      change |(deriv C x)^2|≤_
      rw [abs_of_nonneg (sq_nonneg _)]
      have L:=norm_deriv_le_of_lipschitz (x₀:=x) lip
      rw [Real.norm_eq_abs] at L
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) L 2)).1
  have Q (x : ℝ) : ((S x)^2*Y x)^2=C x^4*(Y x)^2 ∧
      (deriv S x*Y x)^2=(deriv C x)^2*(Y x)^2:=by
    by_cases h : x∈Ioo l (l+w)
    · have E : C =ᶠ[𝓝 x] S:=Filter.mem_of_superset (isOpen_Ioo.mem_nhds h) (fun u hu=>eq hu)
      rw [E.eq_of_nhds,E.deriv_eq]
      constructor <;> ring
    · simp [off x h]
  have IQ : Integrable (fun x=>((S x)^2*Y x)^2):=I₄.congr (.of_forall (fun x=>(Q x).1.symm))
  have IL : Integrable (fun x=>(deriv S x*Y x)^2):=I₂.congr (.of_forall (fun x=>(Q x).2.symm))
  have H := integral_mono_ae ((((IQ.const_mul 513).add (IL.const_mul 34)).add (N.integrable_sq.const_mul 4)).add ip)
    (N.integrable_sq.const_mul K) (by
      filter_upwards [cap] with x hx
      change 513*((S x)^2*Y x)^2+34*(deriv S x*Y x)^2+4*(Y x)^2+p x*(Y x)^2≤K*(Y x)^2
      by_cases h : x∈Ioo l (l+w)
      · linarith only [mul_le_mul_of_nonneg_right (hx h) (sq_nonneg (Y x))]
      · simp [off x h])
  let f:=fun x=>513*((S x)^2*Y x)^2
  let g:=fun x=>34*(deriv S x*Y x)^2
  let h:=fun x=>4*(Y x)^2
  have fi : Integrable f:=IQ.const_mul 513
  have gi : Integrable g:=IL.const_mul 34
  have hi : Integrable h:=N.integrable_sq.const_mul 4
  change (∫ x,((f x+g x)+h x)+p x*(Y x)^2)≤∫ x,K*(Y x)^2 at H
  have fg : Integrable (fun x=>f x+g x):=fi.add gi
  have fgh : Integrable (fun x=>f x+g x+h x):=fg.add hi
  rw [integral_add fgh ip,integral_add fg hi,integral_add fi gi] at H
  simpa only [f,g,h,integral_const_mul] using H

end KS.Stability

