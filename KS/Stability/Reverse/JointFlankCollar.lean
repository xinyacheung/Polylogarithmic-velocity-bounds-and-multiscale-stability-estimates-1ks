import KS.Stability.Reverse.JointFlankSpatialCalculus
import KS.Stability.Clamped.ReverseAncestorChartCalculus
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Reciprocal smooth gauges on the physical rectangle give uniform
time and second-space Lipschitz bounds on the genuine moving collar. -/
theorem reverse_joint_flank_collar {A B δ a b c d : ℝ} (s T l w v e : ℝ)
    (F Ft : ℝ → ℝ → ℝ) (J : FlankSpatialJet (Icc a b ×ˢ Icc c d) F)
    (hc : ContinuousOn (Function.uncurry Ft) (Icc a b ×ˢ Icc c d))
    (ht : ∀ t∈Ioo a b,∀ x∈Ioo c d,HasDerivAt (fun τ => F τ x) (Ft t x) t)
    (maps : MapsTo (ancestorReverseChart s T l w v e)
      (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a b ×ˢ Ioo c d)) :
    let X := ancestorReverseChart s T l w v e
    let H := fun z => F (X z).1 (X z).2
    let Hx := fun z => J.dx (X z).1 (X z).2*(w+e*(T-z.1))
    let S := Icc A B ×ˢ Icc (-δ) (1+δ)
    ∃ (Kxx Kt : ℝ≥0),ContinuousOn H S ∧ ContinuousOn Hx S ∧
      (∀ r∈Icc A B,LipschitzOnWith Kxx (fun y => Hx (r,y)) (Icc (-δ) (1+δ))) ∧
      (∀ y∈Icc (-δ) (1+δ),LipschitzOnWith Kt (fun r => H (r,y)) (Icc A B)) ∧
      ∀ r∈Icc A B,∀ y∈Icc (-δ) (1+δ),HasDerivAt (fun η => H (r,η)) (Hx (r,y)) y := by
  intro X H Hx S
  let D := fun z : ℝ × ℝ => w+e*(T-z.1)
  let HH := fun z => J.ddx (X z).1 (X z).2*D z*D z
  let Dt := fun z => -Ft (X z).1 (X z).2-(v+e*z.2)*J.dx (X z).1 (X z).2
  have xc : Continuous X := by unfold X ancestorReverseChart; fun_prop
  have dc : Continuous D := by dsimp [D]; fun_prop
  have m : MapsTo X S (Icc a b ×ˢ Icc c d) :=
    fun z hz => ⟨mem_Icc_of_Ioo (maps hz).1,mem_Icc_of_Ioo (maps hz).2⟩
  have comp (G : ℝ → ℝ → ℝ) (cg : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc c d)) :
      ContinuousOn (fun z => G (X z).1 (X z).2) S := cg.comp xc.continuousOn m
  have Hc := comp F J.c
  have Hxc := comp J.dx J.cx
  have Hxxc : ContinuousOn HH S := ((comp J.ddx J.cxx).mul dc.continuousOn).mul dc.continuousOn
  have Dtc : ContinuousOn Dt S := (comp Ft hc).neg.sub
    ((show Continuous (fun z : ℝ × ℝ => v+e*z.2) by fun_prop).continuousOn.mul Hxc)
  have compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨k,hk⟩ := compact.exists_bound_of_continuousOn Hxxc
  obtain ⟨mT,hm⟩ := compact.exists_bound_of_continuousOn Dtc
  have sy (r y : ℝ) : HasDerivAt (fun η => (X (r,η)).2) (D (r,y)) y := by
    simpa only [X,D,ancestorReverseChart,id_eq,mul_one] using
      (((hasDerivAt_id y).const_mul (w+e*(T-r))).const_add (l+v*(T-r)))
  refine ⟨k.toNNReal,mT.toNNReal,Hc,Hxc.mul dc.continuousOn,?_,?_,?_⟩
  · intro r hr
    apply (convex_Icc ..).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f':=fun y => HH (r,y))
    · intro y hy
      exact (((J.dd (X (r,y)) (m ⟨hr,hy⟩)).comp y (sy r y)).mul_const (D (r,y))).hasDerivWithinAt
    · intro y hy
      exact_mod_cast (hk (r,y) ⟨hr,hy⟩).trans (Real.le_coe_toNNReal k)
  · intro y hy
    apply (convex_Icc ..).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f':=fun r => Dt (r,y))
    · intro r hr
      have z := maps (x:=(r,y)) ⟨hr,hy⟩
      have jj := J.cx.mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      exact (reverse_affine_chain_at F J.dx s T l w v e r y a b c d _ z
        (ht _ z.1 _ z.2)
        (fun τ hτ x hx => J.d (τ,x) ⟨mem_Icc_of_Ioo hτ,mem_Icc_of_Ioo hx⟩)
        (jj.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds z))).hasDerivWithinAt
    · intro r hr
      exact_mod_cast (hm (r,y) ⟨hr,hy⟩).trans (Real.le_coe_toNNReal mT)
  · intro r hr y hy
    exact (J.d (X (r,y)) (m ⟨hr,hy⟩)).comp y (sy r y)

end KS.Stability

