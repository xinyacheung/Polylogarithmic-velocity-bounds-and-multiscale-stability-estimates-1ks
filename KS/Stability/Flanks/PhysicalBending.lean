import KS.Stability.Reverse.JointFlankCanonicalRegularity
import KS.Stability.Reverse.PhysicalCoercivity
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem macro_flank_physical_bending {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (R : ℝ) (hR : 0<R) {K : ℝ} (hK : 0<K) {r₀ r₁ : ℝ}
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hP : 0<1-3*r₁^4/20)
    {p dp z : CellL2} (jet : CellZeroTraceJet p dp z)
    (t l w : ℝ) (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    let b₀ := fun x => -(Real.log (physicalTwoFlankWeight φ hφ R hR K r₀ r₁ t x))/2
    let G := fun x => (∑ i,(j i).observe 0 0 x t)+b₀ x
    let Y := fun x => Real.exp (G x)*((Real.sqrt w)⁻¹*jetRep z ((x-l)/w))
    let S:=fun x=>deriv (fun ξ=>∑ i,(j i).observe 0 0 ξ t) x+deriv b₀ x
    (∫ x, -(deriv (deriv Y) x+(S x)^2*Y x)^2+
      (2*(S x*deriv Y x)+deriv S x*Y x)^2+(deriv Y x)^2-(S x*Y x)^2)≤
      -(5/16:ℝ)*(∫ x,(deriv (deriv Y) x)^2)+513*(∫ x,((S x)^2*Y x)^2)+
        34*(∫ x,(deriv S x*Y x)^2)+4*(∫ x,(Y x)^2) := by
  intro b₀ G Y S
  obtain ⟨fb,eb,db,sb,k,lk⟩:=reverse_joint_flank_wall_gauge j R hR hK h₀ h₁ hP t l w ht hw htI buf
  obtain ⟨B,A,bv,hB,⟨K',hA⟩,_⟩:=reverse_joint_reference_gauge G S l w hw fb eb db sb lk
  obtain ⟨D,Z,H⟩ : ∃ D Z,C1ZeroExtension (ancestorExp B p) D Z :=
    ⟨_,_,zero_trace_jet_C1 (ancestor_exp_rough_jet jet B A hB hA)⟩
  let Y' := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
  have YY : Y'=Y := reverse_joint_canonical_gauge G (zero_trace_jet_C1 jet) B H l w hw bv
  have off:= (reverse_joint_flank_canonical_regularity j R hR hK h₀ h₁ hP jet t l w ht hw htI buf).2.2.2.2.2.2
  let C:=deriv (fb:ℝ→ℝ)
  have P (x : ℝ) : C x^2*Y x=S x^2*Y x ∧ deriv C x*Y x=deriv S x*Y x ∧
      C x*deriv Y x=S x*deriv Y x ∧ C x*Y x=S x*Y x := by
    by_cases h : x∈Ioo l (l+w)
    · have eq : C =ᶠ[𝓝 x] S := Filter.mem_of_superset (isOpen_Ioo.mem_nhds h) (fun u hu=>sb (mem_Icc_of_Ioo hu))
      rw [eq.eq_of_nhds,eq.deriv_eq]
      exact ⟨rfl,rfl,rfl,rfl⟩
    · have hh : x≤l ∨ l+w≤x:=by simpa only [mem_Ioo,not_and_or,not_lt] using h
      obtain ⟨z₀,z₁⟩:=off x hh
      change Y x=0 at z₀
      change deriv Y x=0 at z₁
      simp only [z₀,z₁,mul_zero,and_self]
  have est:=reverse_physical_coercivity H l w hw C lk
  have mass:=reverse_physical_curvature_mass H l w hw
  change (∫ x,(deriv (deriv Y') x)^2)=_ at mass
  change (∫ x, -(deriv (deriv Y') x+C x^2*Y' x)^2+(2*(C x*deriv Y' x)+deriv C x*Y' x)^2+
    (deriv Y' x)^2-(C x*Y' x)^2)≤_+513*(∫ x,(C x^2*Y' x)^2)+34*(∫ x,(deriv C x*Y' x)^2)+4*(∫ x,(Y' x)^2) at est
  rw [←mass,YY] at est
  simpa only [fun x=>(P x).1,fun x=>(P x).2.1,fun x=>(P x).2.2.1,fun x=>(P x).2.2.2] using est

end KS.Stability
