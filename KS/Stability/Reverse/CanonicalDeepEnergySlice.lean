import KS.Stability.Reverse.ActualSignedGeometrySlice
import KS.Stability.Reverse.CanonicalConjugatedField
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_canonical_deep_energy_slice {a g κ c σ : ℝ} (ha : 0<a)
    (hg : 0<g ∧ g<1) (hκ : 2*κ<a) (hE : 0<4/3-a-2*κ) (h₁ : a+2*κ<4*c/3) (h₃ : a+2*κ+8*c<27*σ) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) {p dp z : CellL2}
      (_H : CellZeroTraceJet p dp z) (t l w K : ℝ),
      let V := scaleAmplitude V₀ g n
      let q := fun y : ℝ => Real.exp (2*∑ i,(j i).observe 0 0 (l+w*y) t)
      0<t → 0<w → 1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      (∀ i,1≤(j i).age) → ((j (Fin.last n)).L : ℝ)=V →
      (∀ x∈Ioo l (l+w),∃ k,ProtectedActualFootPast φ hφ k t x V) →
      (∀ x∈Ioo l (l+w),(j (Fin.last n)).age*V^(2-κ)/2≤(j (Fin.last n)).bareObservation 0 0 t x) →
      (∀ x∈Icc l (l+w),∀ i,∃ pl pr,
        let u := x-(j i).speed*(t-(j i).epoch)
        ProtectedActualFootPast φ hφ pl t ((j i).finiteLeft t u+(j i).speed*(t-(j i).epoch)) K ∧
        ProtectedActualFootPast φ hφ pr t ((j i).finiteRight t u+(j i).speed*(t-(j i).epoch)) K) →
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
          (4-V^(4/3-a-2*κ)/256+C*K^2*V^(-2/3-a))*roughCellPair q p p := by
  obtain ⟨C,m,hC,hm,pay⟩ := reverse_actual_signed_geometry_slice ha hg hκ hE h₁ h₃
  refine ⟨C,m,hC,hm,?_⟩
  intro V₀ n φ hφ j p dp z H t l w K V q ht hw h0 hV wθ cap htI buf ages last past deep feet A G G₀ Δ Y Q L
  obtain ⟨B,D,Z,eq,HB,S⟩ := pay V₀ n φ hφ j H t l w K ht hw h0 hV wθ cap htI buf ages last past deep feet
  let W := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
  have eql : W=Y := reverse_canonical_conjugated_field j (zero_trace_jet_C1 H) B HB t l w hw eq
  have mass := reverse_physical_curvature_mass HB l w hw
  change (∫ x,(deriv (deriv W) x)^2)=w⁻¹^4*‖Z‖^2 at mass
  change (∫ x, -(deriv (deriv W) x+A x^2*W x)^2+(2*(A x*deriv W x)+deriv A x*W x)^2+(deriv W x)^2-(A x*W x)^2)+
    (∫ x,physicalFiniteSignedWeakPressure j 0 0 (t,x)*(W x)^2) ≤
    (∫ x,deriv (physicalKSHeightSlope φ hφ t) x*(W x)^2)/2-
    (1/4:ℝ)*(w⁻¹^4*‖Z‖^2)-(∫ x,Δ x*(W x)^2)/8-
    ((∫ x,G x*(W x)^2)-(∫ x,G₀ x*(W x)^2))+
    (4-V^(4/3-a-2*κ)/256+C*K^2*V^(-2/3-a))*roughCellPair q p p at S
  rw [←mass,eql] at S
  exact S
end KS.Stability
