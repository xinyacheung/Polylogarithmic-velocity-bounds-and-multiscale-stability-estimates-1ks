import KS.Stability.Reverse.JointFlankSpatialFamily
import KS.Stability.Reverse.JointFlankCollar
import KS.Stability.JointWalls.AncestorRegularity
import KS.Stability.PhysicalSpace.FlankActualCoefficients
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Canonical four-slot multiplier on a real moving collar, with the
actual sampled, reciprocal flank weight at the two true endpoints. -/
theorem reverse_joint_flank_test {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (R : ℝ) (hR : 0<R) {K : ℝ} (hK : 0<K) {r₀ r₁ : ℝ}
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hP : 0<1-3*r₁^4/20)
    (s T l w v e a b c d : ℝ) (ha : 0<a) (hab : a≤b) (hcd : c≤d)
    (htI : ∀ i t,t∈Icc a b → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a b → ∀ x∈Icc c d,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {A m h B δ : ℝ} (hA : A<m) (hm : m≤h) (hB : h<B) (hδ : 0<δ)
    (maps : MapsTo (ancestorReverseChart s T l w v e)
      (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a b ×ˢ Ioo c d)) :
    let X := ancestorReverseChart s T l w v e
    let W := physicalTwoFlankWeight φ hφ R hR K r₀ r₁
    let Q := fun z => actualAncestorReverseWeight j s T l w v e z/W (X z).1 (X z).2
    ∃ M : ℝ,Nonempty (FourSlotApproximation m h M
      ![Q,planeY Q,planeY (planeY Q)] (planeT Q)) := by
  intro X W Q
  let G := fun t x => -(Real.log (W t x))/2
  let Gt := fun t x => -(deriv (fun τ => W τ x) t/W t x)/2
  have pos (t x) : 0<W t x := by
    have z := physicalTwoFlankWeight_bounds φ hφ R hR K h₀ h₁ hP t x
    exact z.1.trans_le z.2.1
  obtain ⟨cw,ct⟩ := physicalTwoFlankWeight_joint_time_field φ hφ R hR hK r₀ r₁ ha hab hcd
  have cg : ContinuousOn (Function.uncurry Gt) (Icc a b ×ˢ Icc c d) :=
    ((ct.div cw (fun z _ => (pos z.1 z.2).ne')).neg).div_const 2
  have dg (t) (ht : t∈Ioo a b) (x) (_ : x∈Ioo c d) : HasDerivAt (fun τ => G τ x) (Gt t x) t := by
    have H := (physicalTwoFlankWeight_time_differentiable_actual φ hφ R hR hK r₀ r₁ (ha.trans ht.1) x).hasDerivAt
    exact ((H.log (pos t x).ne').neg).div_const 2
  let J := reverse_joint_flank_log_jet φ hφ R hR hK h₀ h₁ hP ha hab hcd
  obtain ⟨Kg,Lg,gc,gxc,gxx,gt,gd⟩ := reverse_joint_flank_collar s T l w v e G Gt J cg dg maps
  obtain ⟨Hx,Kh,Lh,hc,hxc,hxx,ht,hd⟩ := joint_wall_ancestor_potential_regularity j s T l w v e
    a b c d ha hab htI hBuf hA hm hB hδ maps
  let H := actualAncestorReversePotential j s T l w v e
  let B0 := fun z => G (X z).1 (X z).2
  let C := fun z => H z+B0 z
  have eqQ : Q=fun z => Real.exp (2*C z) := by
    funext z
    change Real.exp (2*H z)/W (X z).1 (X z).2=Real.exp (2*(H z+ -(Real.log (W (X z).1 (X z).2))/2))
    rw [show 2*(H z+ -(Real.log (W (X z).1 (X z).2))/2)=2*H z-Real.log (W (X z).1 (X z).2) by ring,
      Real.exp_sub,Real.exp_log (pos _ _)]
  rw [eqQ]
  exact reverse_exp_collar_approximation hA hm hB hδ C
    (fun z => Hx z+J.dx (X z).1 (X z).2*(w+e*(T-z.1))) (Kh+Kg) (Lh+Lg)
    (hc.continuousOn.add gc) (hxc.add gxc) (fun r hr => (hxx r hr).add (gxx r hr))
    (fun y hy => (ht y hy).add (gt y hy)) (fun r hr y hy => (hd r hr y hy).add (gd r hr y hy))

end KS.Stability

