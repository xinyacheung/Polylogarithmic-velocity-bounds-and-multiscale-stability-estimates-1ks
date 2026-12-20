import KS.Stability.JointWalls.ProtectedSignedShell
import KS.Stability.JointWalls.TiltedCanonicalField
import KS.Stability.JointWalls.ProtectedMoment
import KS.Stability.JointWalls.ProtectedRate
import KS.Stability.JointWalls.TrueFootCharge
import KS.Stability.JointWalls.PressureSplit
import KS.Stability.JointWalls.TiltedAncestorMaterial
import KS.Stability.JointWalls.ProtectedShellCoefficient
import KS.Stability.Reverse.IntegratedDeepCost
import KS.Stability.Reverse.PhysicalWeightedPair
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform in the spatial region, with no deep-gap condition. The actual
weighted jet keeps curvature and material dissipation simultaneously. -/
theorem joint_wall_canonical_signed_shell {a g κ : ℝ} (ha : 0<a)
    (hg : 0<g ∧ g<1) (hκ₀ : 0≤κ) (hκ : 2*κ<a) (hE : 0<4/3-a-2*κ) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) {p dp z : CellL2}
      (_H : CellZeroTraceJet p dp z) (t l w o u β E₀ k : ℝ),
      let V := scaleAmplitude V₀ g n
      let q := fun y : ℝ => Real.exp (2*((∑ i,(j i).observe 0 0 (l+w*y) t)+β*(l+w*y-(o+u*t))))
      0<t → 0<w → 1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      (∀ i,1≤(j i).age) → (∀ x∈Ioo l (l+w),∃ p₀,ProtectedActualFootPast φ hφ p₀ t x V) →
      1≤k → k^3=2*V → |β|≤k → 0≤E₀ →
      (∀ x∈Ioo l (l+w),|physicalKSHeightSlope φ hφ t x-u|≤k^3) →
      (∀ x∈Ioo l (l+w),∀ i,
        let z := x-(j i).speed*(t-(j i).epoch)
        |physicalKSHeightLinearTerm φ hφ t ((j i).finiteLeft t z+(j i).speed*(t-(j i).epoch))|≤E₀ ∧
        |physicalKSHeightLinearTerm φ hφ t ((j i).finiteRight t z+(j i).speed*(t-(j i).epoch))|≤E₀) →
      let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
      let A := fun x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x+β
      let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
      let Y := fun x => Real.exp ((∑ i,(j i).observe 0 0 x t)+β*(x-(o+u*t)))*((Real.sqrt w)⁻¹*jetRep z ((x-l)/w))
      let Q := fun x => A x^2*Y x
      let L := fun x => deriv A x*Y x
      (∫ x, -(deriv (deriv Y) x+Q x)^2+(2*(A x*deriv Y x)+L x)^2+(deriv Y x)^2-(A x*Y x)^2)+
          (∫ x,(physicalFiniteSignedWeakPressure j 0 0 (t,x)-β*(physicalKSHeightSlope φ hφ t x-u))*(Y x)^2) ≤
          -(1/4:ℝ)*(∫ x,(deriv (deriv Y) x)^2)-(∫ x,Δ x*(Y x)^2)/8-(∫ x,G x*(Y x)^2)+
          (C+E₀)*k^4*roughCellPair q p p := by
  obtain ⟨C,m,hC,hm,Pay⟩ := joint_wall_protected_signed_shell ha hg hκ₀ hκ hE
  refine ⟨C,m,hC,hm,?_⟩
  intro V₀ n φ hφ j p dp z H t l w o u β E₀ k V q ht hw h0 hV wθ cap htI buf ages past hk amp tilt hE₀ speed feet G A Δ Y Q L
  obtain ⟨B,hD,Z,hB,hZ,paid⟩ := Pay V₀ n φ hφ j H t l w o u β E₀ k ht hw h0 hV wθ cap htI buf ages past hk amp tilt hE₀ speed feet
  let R := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
  have canon : R=Y := joint_wall_tilted_canonical_field j (zero_trace_jet_C1 H) B hZ t l w o u β hw hB
  have mass := reverse_physical_curvature_mass hZ l w hw
  change (∫ x,(deriv (deriv R) x)^2)=w⁻¹^4*‖Z‖^2 at mass
  change (∫ x, -(deriv (deriv R) x+A x^2*R x)^2+(2*(A x*deriv R x)+deriv A x*R x)^2+(deriv R x)^2-(A x*R x)^2)+
    (∫ x,(physicalFiniteSignedWeakPressure j 0 0 (t,x)-β*(physicalKSHeightSlope φ hφ t x-u))*(R x)^2)≤
    -(1/4:ℝ)*(w⁻¹^4*‖Z‖^2)-(∫ x,Δ x*(R x)^2)/8-(∫ x,G x*(R x)^2)+
    (C+E₀)*k^4*roughCellPair q p p at paid
  rw [←mass,canon] at paid
  exact paid
end KS.Stability
