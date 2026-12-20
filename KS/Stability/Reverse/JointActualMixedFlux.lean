import KS.Stability.Reverse.JointLocalMixedFlux
import KS.Stability.Reverse.JointLocalizedPureTest
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Mixed gradient spending for the actual localized joint column, including cells crossing a physical wall. -/
theorem reverse_joint_actual_mixed_flux {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (r : ℝ) (hr : 0<r) {K r₀ r₁ : ℝ} (hK : 0<K)
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20)
    {t base width : ℝ} (ht : 0<t) (hw : 0<width)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc base (base+width) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {p dp z : CellL2} (jet : CellZeroTraceJet p dp z)
    {ε : ℝ} (hε : 0<ε) (l u : ℝ) (lu : l≤u) (χ : ℝ → ℝ) (cχ : ContDiff ℝ 2 χ) (compact : HasCompactSupport χ)
    (edge : ∀ x,x=l ∨ x=u → (x≤base ∨ base+width≤x) ∨ (χ x=0 ∧ deriv χ x=0)) :
    let bg := fun x => (∑ i,(j i).observe 0 0 x t) + (-(Real.log (physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t x))/2)
    let column := fun x => Real.exp (bg x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
    let Y := fun x => χ x*column x
    let A := deriv (fun x => ∑ i,(j i).observe 0 0 x t)
    (∫ x in l..u,(A x*deriv Y x)^2)≤ε*(∫ x in l..u,(deriv (deriv Y) x)^2)+
      ε⁻¹*(∫ x in l..u,(A x^2*Y x)^2)+4*(∫ x in l..u,(deriv A x*Y x)^2) := by
  intro bg column Y A
  obtain ⟨cy,dz,ac,i₀,i₁,i₂,wall⟩ := reverse_joint_flank_canonical_regularity j r hr hK h₀ h₁ hPos jet t base width ht hw htI buf
  obtain ⟨cy',ac',dz',iz',zero⟩ := reverse_joint_localized_pure_test column χ l u cy (ac l u) dz i₀ i₁ i₂ cχ compact
  have ends (x : ℝ) (hx : x=l ∨ x=u) : Y x=0 ∧ deriv Y x=0 :=
    zero x ((edge x hx).imp (wall x) id)
  obtain ⟨B,_,_,sb,k,lk⟩ := actual_finite_ancestor_common_extension j 0 0 t base (base+width) ht (lt_add_of_pos_right _ hw) htI buf
  let A' := deriv B
  have eqs (x : ℝ) : (A' x*deriv Y x)^2=(A x*deriv Y x)^2 ∧
      (A' x^2*Y x)^2=(A x^2*Y x)^2 ∧ (deriv A' x*Y x)^2=(deriv A x*Y x)^2 := by
    by_cases inside : x∈Ioo base (base+width)
    · have eqA : A'=ᶠ[𝓝 x] A := Filter.mem_of_superset (isOpen_Ioo.mem_nhds inside) (fun y hy => sb (mem_Icc_of_Ioo hy))
      simp only [eqA.eq_of_nhds,eqA.deriv_eq, and_self]
    · have outside : x≤base ∨ base+width≤x := by by_contra! h; exact inside h
      obtain ⟨h,h'⟩ : Y x=0 ∧ deriv Y x=0 := zero x (Or.inl (wall x outside))
      simp [h,h']
  have T := funext (fun x => (eqs x).1)
  have Z := funext (fun x => (eqs x).2.1)
  have H := funext (fun x => (eqs x).2.2)
  have J := reverse_joint_local_mixed_flux A' Y lu hε lk cy' ac' dz' iz'.integrable_sq.intervalIntegrable (ends l (Or.inl rfl)).1 (ends u (Or.inr rfl)).1
  rwa [T,Z,H] at J
end KS.Stability
