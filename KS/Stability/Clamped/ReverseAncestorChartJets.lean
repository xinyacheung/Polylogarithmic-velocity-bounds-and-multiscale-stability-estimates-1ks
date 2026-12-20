import KS.Stability.Clamped.ReverseAncestorChartCalculus

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Canonical time and first spatial slots of the same exponential. -/
theorem reverse_affine_exp_first_slots
    (F Fx : ℝ → ℝ → ℝ) (s T l d v e r y a b c D Bt : ℝ)
    (hpoint : ancestorReverseChart s T l d v e (r,y)∈Ioo a b ×ˢ Ioo c D)
    (ht : HasDerivAt (fun t => F t (ancestorReverseChart s T l d v e (r,y)).2)
      Bt (s+T-r))
    (hx : ∀ t∈Ioo a b,∀ x∈Ioo c D,HasDerivAt (F t) (Fx t x) x)
    (hc : ContinuousAt (Function.uncurry Fx) (ancestorReverseChart s T l d v e (r,y))) :
    let X := ancestorReverseChart s T l d v e
    let q := fun z => Real.exp (2*F (X z).1 (X z).2)
    planeT q (r,y)= -2*q (r,y)*(Bt+(v+e*y)*Fx (X (r,y)).1 (X (r,y)).2) ∧
    planeY q (r,y)=2*q (r,y)*(d+e*(T-r))*Fx (X (r,y)).1 (X (r,y)).2 := by
  dsimp only
  have hr := reverse_affine_chain_at F Fx s T l d v e r y a b c D Bt hpoint ht hx hc
  have hqr := (hr.const_mul 2).exp
  have hy : HasDerivAt (fun z : ℝ => l+v*(T-r)+(d+e*(T-r))*z) (d+e*(T-r)) y := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id y).const_mul (d+e*(T-r))).const_add (l+v*(T-r))
  have hqy := (((hx (s+T-r) hpoint.1
    (ancestorReverseChart s T l d v e (r,y)).2 hpoint.2).comp y hy).const_mul 2).exp
  constructor
  · convert hqr.deriv using 1 <;> dsimp only [planeT,ancestorReverseChart,Function.comp_def]; ring
  · convert hqy.deriv using 1 <;> dsimp only [planeY,ancestorReverseChart,Function.comp_def]; ring

/-- The two canonical slots produce the physical material derivative
without an extra translation/dilation potential. -/
theorem reverse_affine_exp_material_at
    (F Fx : ℝ → ℝ → ℝ) (s T l d v e r y a b c D Bt U : ℝ)
    (hpoint : ancestorReverseChart s T l d v e (r,y)∈Ioo a b ×ˢ Ioo c D)
    (ht : HasDerivAt (fun t => F t (ancestorReverseChart s T l d v e (r,y)).2)
      Bt (s+T-r))
    (hx : ∀ t∈Ioo a b,∀ x∈Ioo c D,HasDerivAt (F t) (Fx t x) x)
    (hc : ContinuousAt (Function.uncurry Fx) (ancestorReverseChart s T l d v e (r,y)))
    (hd : d+e*(T-r)≠0) :
    let X := ancestorReverseChart s T l d v e
    let q := fun z => Real.exp (2*F (X z).1 (X z).2)
    planeT q (r,y)/2+(v+e*y-U)/(d+e*(T-r))*planeY q (r,y)/2=
      -q (r,y)*(Bt+U*Fx (X (r,y)).1 (X (r,y)).2) := by
  dsimp only
  have H := reverse_affine_exp_first_slots F Fx s T l d v e r y a b c D Bt hpoint ht hx hc
  dsimp only at H
  rw [H.1,H.2]
  exact reverse_chart_material_cancel _ Bt _ U v e y _ hd

end KS.Stability
