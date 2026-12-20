import KS.Stability.Clamped.ReverseAncestorAffineCollar
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Positive-width affine sections preserve null sets, not Lebesgue mass.
Only the time reflection is measure preserving. The conclusion is the
nested full-measure statement actually needed by the two integrals. -/
theorem reverse_affine_pullback_ae (s T l d v e : ℝ) (P : ℝ × ℝ → Prop)
    (hP : ∀ᵐ z ∂((volume:Measure ℝ).prod volume),P z) :
    ∀ᵐ r ∂(volume:Measure ℝ),d+e*(T-r)≠0 →
      ∀ᵐ y ∂(volume:Measure ℝ),P (ancestorReverseChart s T l d v e (r,y)) := by
  have H := ((volume:Measure ℝ).measurePreserving_sub_left (s+T)).quasiMeasurePreserving.ae
    (Measure.ae_ae_of_ae_prod hP)
  filter_upwards [H] with r hr
  intro hd
  have hm : QuasiMeasurePreserving (fun y : ℝ => l+v*(T-r)+(d+e*(T-r))*y) volume volume := by
    have H := (measurePreserving_add_left (volume:Measure ℝ) (l+v*(T-r))).quasiMeasurePreserving.comp
      ((volume:Measure ℝ).quasiMeasurePreserving_smul hd)
    exact H
  exact hm.ae hr

/-- Actual affine terminal-age chain rule. In particular dilation e*y
enters with the same NEGATIVE sign as translation v. -/
theorem reverse_affine_chain_at
    (F Fx : ℝ → ℝ → ℝ) (s T l d v e r y a b c D Bt : ℝ)
    (hpoint : ancestorReverseChart s T l d v e (r,y)∈Ioo a b ×ˢ Ioo c D)
    (ht : HasDerivAt (fun t => F t (ancestorReverseChart s T l d v e (r,y)).2)
      Bt (s+T-r))
    (hx : ∀ t∈Ioo a b,∀ x∈Ioo c D,HasDerivAt (F t) (Fx t x) x)
    (hc : ContinuousAt (Function.uncurry Fx) (ancestorReverseChart s T l d v e (r,y))) :
    HasDerivAt (fun ρ => F (ancestorReverseChart s T l d v e (ρ,y)).1
      (ancestorReverseChart s T l d v e (ρ,y)).2)
      (-Bt-(v+e*y)*Fx (s+T-r) (ancestorReverseChart s T l d v e (r,y)).2) r := by
  let x := (ancestorReverseChart s T l d v e (r,y)).2
  have H := hasDerivAt_straight_moving_observation_on_buffer (F:=F) (Q:=Fx)
    (p:=v+e*y) hpoint.1 hpoint.2 ht hx hc
  have htau : HasDerivAt (fun ρ : ℝ => s+T-ρ) (-1) r := (hasDerivAt_id r).const_sub (s+T)
  have Hc := H.comp r htau
  convert Hc using 1
  · funext ρ
    congr 1
    dsimp only [ancestorReverseChart,Function.comp_def,x]
    ring
  · dsimp only [ancestorReverseChart]
    ring

/-- The reflected chart clock and transport cancel BEFORE any estimate.
Both physical coefficients Bt and Bx refer to the same point. -/
theorem reverse_chart_material_cancel
    (q Bt Bx U v e y d : ℝ) (hd : d≠0) :
    (-2*q*(Bt+(v+e*y)*Bx))/2+
      ((v+e*y-U)/d)*(2*q*d*Bx)/2 = -q*(Bt+U*Bx) := by
  field_simp
  ring




end KS.Stability
