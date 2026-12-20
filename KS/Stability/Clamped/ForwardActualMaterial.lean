import KS.Stability.Clamped.ForwardAncestorAffineCollar
import KS.Stability.Reverse.ActualChartMaterial
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- On the forward chart, the two derivatives of the same inverse
exponential cancel the translation and dilation in the material term. -/
theorem actual_forward_affine_exp_material_at
    (F Fx : ℝ → ℝ → ℝ) (s l d v e r y a b c D Bt U : ℝ)
    (hpoint : ancestorForwardChart s l d v e (r,y)∈Ioo a b ×ˢ Ioo c D)
    (ht : HasDerivAt (fun t => F t (ancestorForwardChart s l d v e (r,y)).2)
      Bt (s+r))
    (hx : ∀ t∈Ioo a b,∀ x∈Ioo c D,HasDerivAt (F t) (Fx t x) x)
    (hc : ContinuousAt (Function.uncurry Fx) (ancestorForwardChart s l d v e (r,y)))
    (hd : d+e*r≠0) :
    let X := ancestorForwardChart s l d v e
    let q := fun z => Real.exp ((-2)*F (X z).1 (X z).2)
    planeT q (r,y)/2-(v+e*y-U)/(d+e*r)*planeY q (r,y)/2=
      -q (r,y)*(Bt+U*Fx (X (r,y)).1 (X (r,y)).2) := by
  intro X q
  let x := (X (r,y)).2
  have H := hasDerivAt_straight_moving_observation_on_buffer (F:=F) (Q:=Fx)
    (p:=v+e*y) hpoint.1 hpoint.2 ht hx hc
  have htau : HasDerivAt (fun ρ : ℝ => s+ρ) 1 r := (hasDerivAt_id r).const_add s
  have dr : HasDerivAt (fun ρ => F (X (ρ,y)).1 (X (ρ,y)).2)
      (Bt+(v+e*y)*Fx (s+r) x) r := by
    convert H.comp r htau using 1
    · funext ρ
      congr 1
      change l+v*ρ+(d+e*ρ)*y=l+v*r+(d+e*r)*y+(v+e*y)*((s+ρ)-(s+r))
      ring
    · change Bt+(v+e*y)*Fx (s+r) x=(Bt+(v+e*y)*Fx (s+r) x)*1
      rw [mul_one]
  have hy : HasDerivAt (fun z : ℝ => l+v*r+(d+e*r)*z) (d+e*r) y := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id y).const_mul (d+e*r)).const_add (l+v*r)
  have dy := ((hx (s+r) hpoint.1 x hpoint.2).comp y hy)
  have er : planeT q (r,y)= -2*q (r,y)*(Bt+(v+e*y)*Fx (s+r) x) := by
    convert ((dr.const_mul (-2)).exp).deriv using 1
    · rfl
    · change _=Real.exp ((-2)*F (X (r,y)).1 (X (r,y)).2)*((-2)*(Bt+(v+e*y)*Fx (s+r) x))
      ring
  have ey : planeY q (r,y)= -2*q (r,y)*(d+e*r)*Fx (s+r) x := by
    convert ((dy.const_mul (-2)).exp).deriv using 1
    · rfl
    · change _=Real.exp ((-2)*F (X (r,y)).1 (X (r,y)).2)*((-2)*(Fx (s+r) x*(d+e*r)))
      ring
  rw [er,ey]
  change _= -q (r,y)*(Bt+U*Fx (s+r) x)
  field_simp [hd]
  ring

theorem actual_forward_affine_pullback_ae (s l d v e : ℝ) (P : ℝ × ℝ → Prop)
    (hP : ∀ᵐ z ∂((volume:Measure ℝ).prod volume),P z) :
    ∀ᵐ r ∂(volume:Measure ℝ),d+e*r≠0 →
      ∀ᵐ y ∂(volume:Measure ℝ),P (ancestorForwardChart s l d v e (r,y)) := by
  have H := (measurePreserving_add_left (volume:Measure ℝ) s).quasiMeasurePreserving.ae
    (Measure.ae_ae_of_ae_prod hP)
  filter_upwards [H] with r hr
  intro hd
  have hm : QuasiMeasurePreserving (fun y : ℝ => l+v*r+(d+e*r)*y) volume volume :=
    (measurePreserving_add_left (volume:Measure ℝ) (l+v*r)).quasiMeasurePreserving.comp
      ((volume:Measure ℝ).quasiMeasurePreserving_smul hd)
  exact hm.ae hr
end KS.Stability
