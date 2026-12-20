import KS.Stability.JointWalls.CanonicalSignedShell
import KS.Stability.JointWalls.TiltedRawCell
import KS.Stability.JointWalls.PhysicalJetPayment
import KS.Stability.JointWalls.TiltedCanonicalMass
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
theorem joint_wall_raw_graph_slice {a g κ : ℝ} (ha : 0<a)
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
      let _G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
      let A := fun x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x+β
      let _Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
      let Y := fun x => Real.exp ((∑ i,(j i).observe 0 0 x t)+β*(x-(o+u*t)))*((Real.sqrt w)⁻¹*jetRep z ((x-l)/w))
      let Q := fun x => A x^2*Y x
      let L := fun x => deriv A x*Y x
      (∫ x, -(deriv (deriv Y) x+Q x)^2+(2*(A x*deriv Y x)+L x)^2+(deriv Y x)^2-(A x*Y x)^2)+
          (∫ x,(physicalFiniteSignedWeakPressure j 0 0 (t,x)-β*(physicalKSHeightSlope φ hφ t x-u))*(Y x)^2) +
          (k^4*roughCellPair q p p+w⁻¹^2*roughCellPair q dp dp+w⁻¹^4*roughCellPair q z z)/32 ≤

          (C+E₀)*k^4*roughCellPair q p p := by
  obtain ⟨C,m,hC,hm,Signed⟩ := joint_wall_canonical_signed_shell ha hg hκ₀ hκ hE
  obtain ⟨B,m',hB,hm',Pay⟩ := joint_wall_physical_jet_payment ha hg
  refine ⟨C+B+4115,max m m',by linarith only [hC,hB],hm.trans_le (le_max_left ..),?_⟩
  intro V₀ n φ hφ j p dp z H t l w o u β E₀ k V q ht hw h0 hV wθ cap htI buf ages past hk amp tilt hE₀ speed feet G A Δ Y Q L
  have sm : m≤V := (le_max_left ..).trans hV
  have pm : m'≤V := (le_max_right ..).trans hV
  have sg := Signed V₀ n φ hφ j H t l w o u β E₀ k ht hw h0 sm wθ cap htI buf ages past hk amp tilt hE₀ speed feet
  obtain ⟨NY,off,me⟩ := joint_wall_tilted_canonical_mass j H t l w o u β ht hw htI buf
  have mass := me (fun _ => 1)
  simp only [one_mul] at mass
  change (∫ x,(Y x)^2)=roughCellPair q p p at mass
  have paid := Pay V₀ n φ hφ j t l w β Y ht hw h0 pm wθ cap htI buf ages past NY off
  have raw := joint_wall_tilted_raw_cell j H t l w o u β ht hw htI buf
  let M := roughCellPair q p p
  let D := ∫ x,(deriv (deriv Y) x)^2
  let J := 513*(∫ x,(Q x)^2)+34*(∫ x,(L x)^2)
  let N := w⁻¹^2*roughCellPair q dp dp+w⁻¹^4*roughCellPair q z z
  let G₀ := ∫ x,G x*(Y x)^2
  let Δ₀ := ∫ x,Δ x*(Y x)^2
  let sp := (∫ x, -(deriv (deriv Y) x+Q x)^2+(2*(A x*deriv Y x)+L x)^2+(deriv Y x)^2-(A x*Y x)^2)+
    (∫ x,(physicalFiniteSignedWeakPressure j 0 0 (t,x)-β*(physicalKSHeightSlope φ hφ t x-u))*(Y x)^2)
  change sp≤-(1/4:ℝ)*D-Δ₀/8-G₀+(C+E₀)*k^4*M at sg
  change J≤Δ₀/8+(B*V^(4/3:ℝ)+4104*β^4)*(∫ x,(Y x)^2) at paid
  change N≤6*D+9*(∫ x,(Y x)^2)+4*J at raw
  rw [mass] at paid raw
  have mp : 0≤M := by change 0≤roughCellPair q p p;rw [←mass]; exact integral_nonneg (fun _ => sq_nonneg _)
  have dpos : 0≤D := integral_nonneg (fun _ => sq_nonneg _)
  have pre := scaleAmplitude_prefix_ge h0 hg sm
  have wpos (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [wθ]; exact Real.rpow_nonneg ((zero_lt_one.trans hm).le.trans (pre i.val (Nat.le_of_lt_succ i.isLt))) _
  have ep : 0≤Δ₀ := integral_nonneg (fun x => mul_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (wpos i) (sq_nonneg _))) (sq_nonneg _))
  have gp : 0≤G₀ := by
    apply integral_nonneg
    intro x
    apply mul_nonneg _ (sq_nonneg _)
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (div_nonneg (wpos i) (by norm_num))
    unfold PhysicalFiniteHeightLayer.observedGeometry finiteClippedEnvelopeGeometry
    exact div_nonneg (mul_nonneg (Real.sSup_nonneg' ⟨0,Or.inl rfl,le_rfl⟩)
      (Real.sSup_nonneg' ⟨0,Or.inl rfl,le_rfl⟩)) (by positivity)
  have k0 := zero_le_one.trans hk
  have v0 : 0<V := (zero_lt_one.trans hm).trans_le sm
  have big : V^(4/3:ℝ)≤k^4 := by
    have H := Real.rpow_le_rpow v0.le (show V≤k^3 by linarith only [amp,v0]) (by norm_num : (0:ℝ)≤4/3)
    rw [←Real.rpow_natCast_mul k0,show (3:ℕ)*(4/3:ℝ)=4 by norm_num] at H
    exact H.trans_eq (Real.rpow_natCast k 4)
  have bt : β^4≤k^4 := by simpa only [←abs_pow,abs_of_nonneg (show 0≤β^4 by positivity)] using pow_le_pow_left₀ (abs_nonneg β) tilt 4
  have bcost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left big (zero_le_one.trans hB)) mp
  have tcost := mul_le_mul_of_nonneg_right bt mp
  have km := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=4) hk) mp
  have bm : 0≤B*k^4*M := mul_nonneg (mul_nonneg (zero_le_one.trans hB) (by positivity)) mp
  change sp+(k^4*M+w⁻¹^2*roughCellPair q dp dp+w⁻¹^4*roughCellPair q z z)/32≤_
  change w⁻¹^2*roughCellPair q dp dp+w⁻¹^4*roughCellPair q z z≤_ at raw
  change sp+(k^4*M+w⁻¹^2*roughCellPair q dp dp+w⁻¹^4*roughCellPair q z z)/32≤(C+B+4115+E₀)*k^4*M
  nlinarith only [sg,raw,paid,ep,gp,dpos,bcost,tcost,km,bm,mp]
end KS.Stability
