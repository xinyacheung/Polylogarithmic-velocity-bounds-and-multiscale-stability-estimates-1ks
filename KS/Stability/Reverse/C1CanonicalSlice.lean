import KS.Stability.Reverse.ActualDeepGeometrySlice
import KS.Stability.JointWalls.TrueFootCharge
import KS.Stability.JointWalls.PressureSplit
import KS.Stability.Reverse.CanonicalConjugatedField
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_c1_canonical_slice {a g κ c σ : ℝ} (ha : 0<a)
    (hg : 0<g ∧ g<1) (hκ : 2*κ<a) (hE : 0<4/3-a-2*κ) (h₁ : a+2*κ<4*c/3) (h₃ : a+2*κ+8*c<27*σ) :
    ∃ m : ℝ,1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) {p dp z : CellL2}
      (_H : CellZeroTraceJet p dp z) (t l w E : ℝ),
      let V := scaleAmplitude V₀ g n
      let q := fun y : ℝ => Real.exp (2*∑ i,(j i).observe 0 0 (l+w*y) t)
      0<t → 0<w → 0≤E → 1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      (∀ i,1≤(j i).age) → ((j (Fin.last n)).L : ℝ)=V →
      (∀ x∈Ioo l (l+w),∃ k,ProtectedActualFootPast φ hφ k t x V) →
      (∀ x∈Ioo l (l+w),(j (Fin.last n)).age*V^(2-κ)/2≤(j (Fin.last n)).bareObservation 0 0 t x) →
      (∀ x∈Ioo l (l+w),∀ i,
        let z := x-(j i).speed*(t-(j i).epoch)
        |physicalKSHeightLinearTerm φ hφ t ((j i).finiteLeft t z+(j i).speed*(t-(j i).epoch))|≤E ∧
        |physicalKSHeightLinearTerm φ hφ t ((j i).finiteRight t z+(j i).speed*(t-(j i).epoch))|≤E) →
      let A := deriv (fun x => ∑ i,(j i).observe 0 0 x t)
      let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
      let G₀ := fun x => (j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry 0 0 t x)
      let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
      let Y := fun x => Real.exp (∑ i,(j i).observe 0 0 x t)*((Real.sqrt w)⁻¹*jetRep z ((x-l)/w))
      let Q := fun x => A x^2*Y x
      let L := fun x => deriv A x*Y x
      (∫ x, -(deriv (deriv Y) x+Q x)^2+(2*(A x*deriv Y x)+L x)^2+(deriv Y x)^2-(A x*Y x)^2)+
          (∫ x,physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2) ≤
          (∫ x,deriv (physicalKSHeightSlope φ hφ t) x*(Y x)^2)/2-
          (1/4:ℝ)*(∫ x,(deriv (deriv Y) x)^2)-(∫ x,Δ x*(Y x)^2)/8-
          ((∫ x,G x*(Y x)^2)-(∫ x,G₀ x*(Y x)^2))+
          (4-V^(4/3-a-2*κ)/256+E*V^(-2/3-a))*roughCellPair q p p := by
  obtain ⟨m,hm,Cut⟩ := reverse_actual_deep_geometry_slice ha hg hκ hE h₁ h₃
  obtain ⟨k,hk,Fee⟩ := joint_wall_true_foot_charge ha hg
  refine ⟨max m k,hm.trans_le (le_max_left ..),?_⟩
  intro V₀ n φ hφ j p dp z H t l w E V q ht hw hER h0 hV wθ cap htI buf ages last past deep feet A G G₀ Δ
  obtain ⟨B,hD,Z,hB,hZ,coer⟩ := Cut V₀ n φ hφ j H t l w ht hw h0 ((le_max_left ..).trans hV)
    wθ cap htI buf ages last past deep
  intro Y Q L
  let W := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
  have eql : W=Y := reverse_canonical_conjugated_field j (zero_trace_jet_C1 H) B hZ t l w hw hB
  have mass := reverse_physical_curvature_mass hZ l w hw
  change (∫ x,(deriv (deriv W) x)^2)=w⁻¹^4*‖Z‖^2 at mass
  rw [eql] at mass
  have off (x : ℝ) (hx : x∉Ioo l (l+w)) : Y x=0 := by
    have d : (x-l)/w≤0 ∨ 1≤(x-l)/w := by
      by_cases h : x≤l
      · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw.le)
      · apply Or.inr
        apply (le_div_iff₀ hw).mpr
        have := le_of_not_gt (fun h' => hx ⟨lt_of_not_ge h,h'⟩)
        linarith
    rw [←eql]
    dsimp only [W]
    rw [(hZ.outside _ d).1,mul_zero]
  have NY : MemLp W 2 volume := (reverse_physical_zero_jet hZ l w hw).2.2.2.2.1
  rw [eql] at NY
  let F := fun x => ∑ i,(j i).θ/2*(j i).observedFootError 0 0 (t,x)
  let e := physicalKSHeightLinearTerm φ hφ t
  let S := fun x => physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2
  let U := physicalKSHeightSlope φ hφ t
  obtain ⟨iF,paid⟩ := Fee V₀ n φ hφ j t l w E Y NY off h0 ((le_max_right ..).trans hV) hER wθ cap feet
  have split := (joint_wall_pressure_split_of_integrable j t l w ht htI Y NY off iF).2
  change (∫ x,S x)=(∫ x,deriv U x*(Y x)^2)/2-((∑ i,(j i).θ)/2)*(∫ x,e x*(Y x)^2)+
    (∫ x,F x*(Y x)^2)-(∫ x,G x*(Y x)^2)-(∫ x,Δ x*(Y x)^2)/4 at split
  have ms := reverse_physical_weighted_pair B p hD Z hZ l w hw (fun _ => 1)
  simp only [one_mul] at ms
  change (∫ x,(W x)^2)=_ at ms
  rw [eql] at ms
  have actual : (∫ x,(Y x)^2)=roughCellPair q p p := by
    apply ms.trans
    apply integral_congr_ae (μ := cellMeasure)
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with x hx
    dsimp only [q]
    rw [hB x (mem_Icc_of_Ioc hx)]
  change (∫ x,F x*(Y x)^2)≤(E*V^(-2/3-a))*(∫ x,(Y x)^2) at paid
  rw [actual] at paid
  let sp := ∫ x, -(deriv (deriv Y) x+Q x)^2+(2*(A x*deriv Y x)+L x)^2+(deriv Y x)^2-(A x*Y x)^2
  change (∫ x, -(deriv (deriv W) x+A x^2*W x)^2+(2*(A x*deriv W x)+deriv A x*W x)^2+(deriv W x)^2-(A x*W x)^2)-((∑ i,(j i).θ)/2)*(∫ x,e x*(W x)^2)-(∫ x,Δ x*(W x)^2)/4-(∫ x,G x*(W x)^2)≤
    -(1/4:ℝ)*(w⁻¹^4*‖Z‖^2)-(∫ x,Δ x*(W x)^2)/8-((∫ x,G x*(W x)^2)-(∫ x,G₀ x*(W x)^2))+
    (4-V^(4/3-a-2*κ)/256)*roughCellPair q p p at coer
  rw [eql,←mass] at coer
  change sp+(∫ x,S x)≤(∫ x,deriv U x*(Y x)^2)/2-(1/4:ℝ)*(∫ x,(deriv (deriv Y) x)^2)-
    (∫ x,Δ x*(Y x)^2)/8-((∫ x,G x*(Y x)^2)-(∫ x,G₀ x*(Y x)^2))+
    (4-V^(4/3-a-2*κ)/256+E*V^(-2/3-a))*roughCellPair q p p
  linarith only [coer,split,paid]
end KS.Stability


