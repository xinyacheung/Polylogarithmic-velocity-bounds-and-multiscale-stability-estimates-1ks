import KS.Stability.JointWalls.AncestorRegularity
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
noncomputable def jointAncestorDaviesPotential {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (s T l d v e o u β : ℝ) (z : TestPlane) :=
  let X := ancestorReverseChart s T l d v e z
  actualAncestorReversePotential j s T l d v e z+β*(X.2-(o+u*X.1))
/-- Either sign of the physical Davies tilt is admissible on the very
same collar as the finite rough ancestor weight, including both endpoints. -/
theorem joint_wall_tilted_ancestor_test
    {n : ℕ} {φ : H1} {hφ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (s T l d v e o u β : ℝ) (a₀ b₀ c₀ d₀ : ℝ) (ha₀ : 0<a₀) (hab₀ : a₀≤b₀)
    (htI : ∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {A a b B δ : ℝ} (ha : A<a) (hab : a≤b) (hb : b<B) (hδ : 0<δ)
    (hMap : MapsTo (ancestorReverseChart s T l d v e)
      (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀)) :
    let q := fun z => Real.exp (2*jointAncestorDaviesPotential j s T l d v e o u β z)
    ∃ M : ℝ,Nonempty (FourSlotApproximation a b M
      ![q,planeY q,planeY (planeY q)] (planeT q)) := by
  let H := actualAncestorReversePotential j s T l d v e
  let X := ancestorReverseChart s T l d v e
  let tilt := fun z : TestPlane => β*((X z).2-(o+u*(X z).1))
  let D := fun r => d+e*(T-r)
  let N := jointAncestorDaviesPotential j s T l d v e o u β
  obtain ⟨Hx,Kxx,Kt,hH,hX,hxx,ht,hdH⟩ := joint_wall_ancestor_potential_regularity j s T l d v e
    a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf ha hab hb hδ hMap
  let C : ℝ≥0 := ⟨|β| *(|u-v|+|e| *(1+δ)),by positivity⟩
  have tcont : Continuous tilt := by unfold tilt X ancestorReverseChart; fun_prop
  apply reverse_exp_collar_approximation ha hab hb hδ N (fun z => Hx z+β*D z.1) Kxx (Kt+C)
  · exact (hH.add tcont).continuousOn
  · exact hX.add (by unfold D; fun_prop)
  · intro r hr
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Real.dist_eq,add_sub_add_right_eq_sub] using (hxx r hr).dist_le_mul x hx y hy
  · intro y hy
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr t ht'
    have h := (ht y hy).dist_le_mul r hr t ht'
    have hsize : |y|≤1+δ := abs_le.mpr ⟨by linarith only [hy.1],hy.2⟩
    have slope : |β*(u-v-e*y)|≤C := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        |u-v-e*y|≤|u-v|+|e*y| := abs_sub _ _
        _ ≤ _ := by rw [abs_mul]; exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsize (abs_nonneg _))
    have delta : tilt (r,y)-tilt (t,y)=β*(u-v-e*y)*(r-t) := by
      dsimp [tilt,X,ancestorReverseChart]; ring
    rw [Real.dist_eq,Real.dist_eq] at h ⊢
    change |H (r,y)+tilt (r,y)-(H (t,y)+tilt (t,y))|≤_
    rw [show H (r,y)+tilt (r,y)-(H (t,y)+tilt (t,y))=(H (r,y)-H (t,y))+(tilt (r,y)-tilt (t,y)) by ring]
    refine (abs_add_le ..).trans ?_
    rw [delta,abs_mul,NNReal.coe_add,add_mul]
    exact add_le_add h (mul_le_mul_of_nonneg_right slope (abs_nonneg _))
  · intro r hr y hy
    have hdy : HasDerivAt (fun z => tilt (r,z)) (β*D r) y := by
      dsimp only [tilt,X,ancestorReverseChart,D]
      convert (((((hasDerivAt_id y).const_mul (d+e*(T-r))).const_add (l+v*(T-r))).sub_const (o+u*(s+T-r))).const_mul β) using 1 <;> simp
    exact (hdH r hr y hy).add hdy
end KS.Stability