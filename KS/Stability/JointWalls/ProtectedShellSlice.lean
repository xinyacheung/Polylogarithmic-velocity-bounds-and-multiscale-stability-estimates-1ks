import KS.Stability.JointWalls.TiltedCoerciveSlice
import KS.Stability.JointWalls.ProtectedShellCoefficient
import KS.Stability.Reverse.IntegratedDeepCost
import KS.Stability.Reverse.PhysicalWeightedPair
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform in the spatial region, with no deep-gap condition. The actual
weighted jet keeps curvature and material dissipation simultaneously. -/
theorem joint_wall_protected_shell_slice {a g κ : ℝ} (ha : 0<a)
    (hg : 0<g ∧ g<1) (hκ : 2*κ<a) (hE : 0<4/3-a-2*κ) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) {p dp z : CellL2}
      (_H : CellZeroTraceJet p dp z) (t l w o u β : ℝ),
      let V := scaleAmplitude V₀ g n
      let q := fun y : ℝ => Real.exp (2*((∑ i,(j i).observe 0 0 (l+w*y) t)+β*(l+w*y-(o+u*t))))
      0<t → 0<w → 1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      (∀ i,1≤(j i).age) → (∀ x∈Ioo l (l+w),∃ p₀,ProtectedActualFootPast φ hφ p₀ t x V) →
      let A := fun x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x+β
      let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
      ∃ (B : C(ℝ,ℝ)) (D Z : CellL2),
        (∀ y∈Icc (0:ℝ) 1,B y=(∑ i,(j i).observe 0 0 (l+w*y) t)+β*(l+w*y-(o+u*t))) ∧
        C1ZeroExtension (ancestorExp B p) D Z ∧
        let Y := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
        let Q := fun x => A x^2*Y x
        let L := fun x => deriv A x*Y x
        (∫ x, -(deriv (deriv Y) x+Q x)^2+(2*(A x*deriv Y x)+L x)^2+(deriv Y x)^2-(A x*Y x)^2)-
          ((∑ i,(j i).θ)/2)*(∫ x,physicalKSHeightLinearTerm φ hφ t x*(Y x)^2)-
          (∫ x,Δ x*(Y x)^2)/4 ≤
          -(1/4:ℝ)*(w⁻¹^4*‖Z‖^2)-(∫ x,Δ x*(Y x)^2)/8+
          (4+V^(4/3-a-2*κ)/256+C*V^(4/3:ℝ)+4104*β^4)*roughCellPair q p p := by
  obtain ⟨m,hm,Cut⟩ := joint_wall_tilted_coercive_slice ha hg hκ hE
  obtain ⟨C,k,hC,hk,Budget⟩ := joint_wall_protected_shell_coefficient ha hg
  refine ⟨C,max m k,hC,hm.trans_le (le_max_left ..),?_⟩
  intro V₀ n φ hφ j p dp z H t l w o u β V q ht hw h0 hV wθ cap htI buf ages past A Δ
  obtain ⟨B,hD,Z,hB,hZ,coer⟩ := Cut V₀ n φ hφ j H t l w o u β ht hw h0 ((le_max_left ..).trans hV)
    wθ cap htI buf (.of_forall past)
  obtain ⟨_,cut⟩ := Budget V₀ n φ hφ j t l w β ht hw h0 ((le_max_right ..).trans hV) wθ cap htI buf ages past
  refine ⟨B,hD,Z,hB,hZ,?_⟩
  intro Y Q L
  let c := C*V^(4/3:ℝ)+4104*β^4
  have off (x : ℝ) (hx : x∉Ioo l (l+w)) : Y x=0 := by
    have d : (x-l)/w≤0 ∨ 1≤(x-l)/w := by
      by_cases h : x≤l
      · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw.le)
      · apply Or.inr
        apply (le_div_iff₀ hw).mpr
        have := le_of_not_gt (fun h' => hx ⟨lt_of_not_ge h,h'⟩)
        linarith
    dsimp only [Y]
    rw [(hZ.outside _ d).1,mul_zero]
  have pay : ∀ᵐ x ∂volume,(513*A x^4+34*(deriv A x)^2+0)*(Y x)^2≤(Δ x/8+c)*(Y x)^2 := by
    filter_upwards [cut] with x hx
    by_cases wall : x∈Ioo l (l+w)
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      change 513*A x^4+34*(deriv A x)^2+0≤Δ x/8+(C*V^(4/3:ℝ)+4104*β^4)
      simpa only [add_zero,add_assoc] using hx wall
    · simp [off x wall]
  have NY := (reverse_physical_zero_jet hZ l w hw).2.2.2.2.1
  obtain ⟨_,_,iD⟩ := reverse_material_slice_integrable j t (Fin.last n) htI Y NY
  have Gpay := reverse_integrate_deep_cost ((measurable_deriv _).add measurable_const) NY iD
    (hG:=NY.integrable_sq.const_mul c) (k:=0) le_rfl pay
  have ms := reverse_physical_weighted_pair B p hD Z hZ l w hw (fun _ => 1)
  simp only [one_mul] at ms
  have actual : (∫ x,(Y x)^2)=roughCellPair q p p := by
    apply ms.trans
    apply integral_congr_ae (μ := cellMeasure)
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with x hx
    dsimp only [q]
    rw [hB x (mem_Icc_of_Ioc hx)]
  simp only [zero_mul,add_zero,integral_const_mul] at Gpay
  change 513*(∫ x,(Q x)^2)+34*(∫ x,(L x)^2)≤(∫ x,Δ x*(Y x)^2)/8+
    (C*V^(4/3:ℝ)+4104*β^4)*(∫ x,(Y x)^2) at Gpay
  rw [actual] at Gpay
  change _≤-(1/4:ℝ)*(w⁻¹^4*‖Z‖^2)+513*(∫ x,(Q x)^2)+34*(∫ x,(L x)^2)+
    (4+V^(4/3-a-2*κ)/256)*roughCellPair q p p at coer
  linarith only [coer,Gpay]
end KS.Stability
