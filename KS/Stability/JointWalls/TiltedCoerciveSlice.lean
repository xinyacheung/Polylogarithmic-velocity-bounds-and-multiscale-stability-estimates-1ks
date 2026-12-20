import KS.Stability.JointWalls.TiltedDeepLinear
import KS.Stability.Reverse.PhysicalCoercivity
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem joint_wall_tilted_coercive_slice {a g κ : ℝ} (ha : 0<a)
    (hg : 0<g ∧ g<1) (hκ : 2*κ<a) (hE : 0<4/3-a-2*κ) :
    ∃ m : ℝ,1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) {p dp z : CellL2}
      (_H : CellZeroTraceJet p dp z) (t l w o u β : ℝ),
      let V := scaleAmplitude V₀ g n
      let q := fun y : ℝ => Real.exp (2*((∑ i,(j i).observe 0 0 (l+w*y) t)+β*(l+w*y-(o+u*t))))
      0<t → 0<w → 1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      (∀ᵐ x ∂volume,x∈Ioo l (l+w) → ∃ k,ProtectedActualFootPast φ hφ k t x V) →
      let A := fun x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x+β
      ∃ (B : C(ℝ,ℝ)) (D Z : CellL2),
        (∀ y∈Icc (0:ℝ) 1,B y=(∑ i,(j i).observe 0 0 (l+w*y) t)+β*(l+w*y-(o+u*t))) ∧
        C1ZeroExtension (ancestorExp B p) D Z ∧
        let Y := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
        let Q := fun x => A x^2*Y x
        let L := fun x => deriv A x*Y x
        (∫ x, -(deriv (deriv Y) x+Q x)^2+(2*(A x*deriv Y x)+L x)^2+(deriv Y x)^2-(A x*Y x)^2)-
          ((∑ i,(j i).θ)/2)*(∫ x,physicalKSHeightLinearTerm φ hφ t x*(Y x)^2) ≤
          -(1/4:ℝ)*(w⁻¹^4*‖Z‖^2)+513*(∫ x,(Q x)^2)+34*(∫ x,(L x)^2)+
            (4+V^(4/3-a-2*κ)/256)*roughCellPair q p p := by
  obtain ⟨m,hm,Pay⟩ := joint_wall_tilted_deep_linear_slice ha hg hκ hE
  refine ⟨m,hm,?_⟩
  intro V₀ n φ hφ j p dp z H t l w o u β V q ht hw h0 hV wθ cap htI buf past A
  obtain ⟨B,hD,Z,hB,hZ,mass,lin⟩ := Pay V₀ n φ hφ j H t l w o u β ht hw h0 hV wθ cap htI buf past
  refine ⟨B,hD,Z,hB,hZ,?_⟩
  intro Y Q L
  obtain ⟨b,_,_,hA,K,hK⟩ := actual_finite_ancestor_common_extension j 0 0 t l (l+w) ht
    (lt_add_of_pos_right _ hw) htI buf
  let S := fun x => deriv b x+β
  have hS : LipschitzWith K S := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [S,Real.dist_eq,add_sub_add_right_eq_sub] using hK.dist_le_mul x y
  have slope (x : ℝ) (hx : x∈Icc l (l+w)) : S x=A x := congrArg (fun z => z+β) (hA hx)
  have E := reverse_physical_coercivity hZ l w hw S hS
  have C := reverse_physical_curvature_mass hZ l w hw
  change (∫ x,(deriv (deriv Y) x)^2)=_ at C
  have id (x : ℝ) (hx : x∈Ioo l (l+w)) : deriv S x=deriv A x := by
    have HN : S =ᶠ[𝓝 x] A := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx)
      (fun y hy => slope y (mem_Icc_of_Ioo hy))
    exact HN.deriv_eq
  have first := (reverse_physical_zero_jet hZ l w hw).2.2.2.2.2.2.2.1
  have off (x : ℝ) (hx : x∉Ioo l (l+w)) : Y x=0 ∧ deriv Y x=0 := by
    have k : (x-l)/w≤0 ∨ 1≤(x-l)/w := by
      by_cases h : x≤l
      · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw.le)
      · apply Or.inr
        apply (le_div_iff₀ hw).mpr
        have := le_of_not_gt (fun h' => hx ⟨lt_of_not_ge h,h'⟩)
        linarith
    obtain ⟨p0,d0⟩ := hZ.outside _ k
    exact ⟨by dsimp only [Y];rw [p0,mul_zero],by rw [first,d0,mul_zero]⟩
  have EQ (x : ℝ) : S x^2*Y x=Q x := by
    by_cases h : x∈Ioo l (l+w)
    · exact congrArg (fun v : ℝ => v^2*Y x) (slope x (mem_Icc_of_Ioo h))
    · simp [Q,(off x h).1]
  have EL (x : ℝ) : deriv S x*Y x=L x := by
    by_cases h : x∈Ioo l (l+w)
    · exact congrArg (fun v : ℝ => v*Y x) (id x h)
    · simp [L,(off x h).1]
  have EW (x : ℝ) : S x*Y x=A x*Y x := by
    by_cases h : x∈Ioo l (l+w)
    · rw [show S x=A x from slope x (mem_Icc_of_Ioo h)]
    · simp [(off x h).1]
  have EP (x : ℝ) : S x*deriv Y x=A x*deriv Y x := by
    by_cases h : x∈Ioo l (l+w)
    · rw [show S x=A x from slope x (mem_Icc_of_Ioo h)]
    · simp [(off x h).2]
  change (∫ x, -(deriv (deriv Y) x+S x^2*Y x)^2+(2*(S x*deriv Y x)+deriv S x*Y x)^2+
    (deriv Y x)^2-(S x*Y x)^2)≤-(5/16:ℝ)*(w⁻¹^4*‖Z‖^2)+513*(∫ x,(S x^2*Y x)^2)+
    34*(∫ x,(deriv S x*Y x)^2)+4*(∫ x,(Y x)^2) at E
  simp only [EQ,EL,EW,EP] at E
  change (∫ x,(Y x)^2)=roughCellPair q p p at mass
  rw [mass] at E
  change -((∑ i,(j i).θ)/2)*(∫ x,physicalKSHeightLinearTerm φ hφ t x*(Y x)^2)≤
    (∫ x,(deriv (deriv Y) x)^2)/16+(V^(4/3-a-2*κ)/256)*roughCellPair q p p at lin
  rw [C] at lin
  linarith only [E,lin]

end KS.Stability
