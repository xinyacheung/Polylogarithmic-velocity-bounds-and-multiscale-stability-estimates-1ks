import KS.Stability.Reverse.JointFlankChart
import KS.Stability.Reverse.ActualChartPressure
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

private theorem quotient_price (q z qt qy wt wx U p d Ux P : ℝ)
    (hz : z≠0) (hd : d≠0) (base : qt/2+(p-U)/d*qy/2+q*Ux/2=q*P) :
    ((qt*z-q*(-wt-p*wx))/z^2)/2+(p-U)/d*((qy*z-q*(d*wx))/z^2)/2+
      (q/z)*Ux/2=(q/z)*(P+(wt+U*wx)/(2*z)) := by
  field_simp [hd,hz] at base ⊢
  linear_combination z*base

/-- On the real reverse moving wall the finite ancestor density times
the reciprocal of the sampled small-age weight produces the signed
material logarithm of that *same* sampled weight. -/
theorem reverse_joint_flank_pressure {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (cert : ∀ i,ObservedAncestorProtection (j i))
    (R : ℝ) (hR : 0<R) {K : ℝ} (hK : 0<K) {r₀ r₁ : ℝ}
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hbound : 0<1-3*r₁^4/20)
    (s T l w v e a b c d : ℝ) (ha : 0<a) (hab : a≤b)
    (htI : ∀ i t,t∈Icc a b → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a b → ∀ x∈Icc c d,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    let X := ancestorReverseChart s T l w v e
    let W := physicalTwoFlankWeight φ hφ R hR K r₀ r₁
    let q := actualAncestorReverseWeight j s T l w v e
    let Q := fun z => q z/W (X z).1 (X z).2
    let U := physicalKSHeightSlope φ hφ
    ∀ᵐ r ∂(volume:Measure ℝ),w+e*(T-r)≠0 →
      ∀ᵐ y ∂(volume:Measure ℝ),X (r,y)∈Ioo a b ×ˢ Ioo c d →
      (∀ i,X (r,y)∈(cert i).domain 0 0) →
      let z := X (r,y)
      planeT Q (r,y)/2+(v+e*y-U z.1 z.2)/(w+e*(T-r))*planeY Q (r,y)/2+
        Q (r,y)*deriv (U z.1) z.2/2=Q (r,y)*(physicalFiniteSignedWeakPressure j 0 0 z+
          (deriv (fun τ => W τ z.2) z.1+U z.1 z.2*deriv (W z.1) z.2)/(2*W z.1 z.2)) := by
  intro X W q Q U
  let F := fun t x => ∑ i,(j i).observe 0 0 x t
  let Fx := fun t => deriv (F t)
  obtain ⟨L,hL⟩ := finite_ancestor_rectangle_spatial j 0 0 a b c d ha hab htI hBuf
  have C := finite_ancestor_rectangle_slope_continuous j 0 0 a b c d ha hab htI hBuf
  have A := reverse_affine_pullback_ae s T l w v e _ (finite_observed_axes_ae j 0 0)
  have B := reverse_actual_chart_pressure j cert s T l w v e a b c d ha hab htI hBuf
  filter_upwards [A,B] with r A B
  intro hw
  filter_upwards [A hw,B hw] with y A B
  intro hz hD z
  have base := B hz hD
  have pos := physicalTwoFlankWeight_bounds φ hφ R hR K h₀ h₁ hbound z.1 z.2
  have hn : W z.1 z.2 ≠ 0 := (pos.1.trans_le pos.2.1).ne'
  have co := reverse_joint_flank_chart φ hφ R hR hK r₀ r₁ s T l w v e r y a b c d ha hz
  have dx (t : ℝ) (ht : t∈Ioo a b) (x : ℝ) (hx : x∈Ioo c d) :
      HasDerivAt (F t) (Fx t x) x := ((hL t (mem_Icc_of_Ioo ht)).1 x (mem_Icc_of_Ioo hx)).hasDerivAt
  have ht := reverse_affine_chain_at F Fx s T l w v e r y a b c d _ hz A.1 dx
    (C.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz))
  have hy := (dx z.1 hz.1 z.2 hz.2).comp y
      (((hasDerivAt_id y).const_mul (w+e*(T-r))).const_add (l+v*(T-r)))
  have dt : HasDerivAt (fun r => q (r,y)) (planeT q (r,y)) r :=
    (ht.const_mul 2).exp.differentiableAt.hasDerivAt
  have dy : HasDerivAt (fun y => q (r,y)) (planeY q (r,y)) y :=
    (hy.const_mul 2).exp.differentiableAt.hasDerivAt
  have tq := (dt.div co.1 hn).deriv
  have yq := (dy.div co.2 hn).deriv
  change planeT Q (r,y)=(planeT q (r,y)*W z.1 z.2-q (r,y)*_)/(W z.1 z.2)^2 at tq
  change planeY Q (r,y)=(planeY q (r,y)*W z.1 z.2-q (r,y)*_)/(W z.1 z.2)^2 at yq
  rw [tq,yq]
  change planeT q (r,y)/2+(v+e*y-U z.1 z.2)/(w+e*(T-r))*planeY q (r,y)/2+
    q (r,y)*deriv (U z.1) z.2/2=q (r,y)*physicalFiniteSignedWeakPressure j 0 0 z at base
  exact quotient_price (q (r,y)) (W z.1 z.2) _ _ _ _ (U z.1 z.2) (v+e*y) (w+e*(T-r)) _ _ hn hw base

end KS.Stability

