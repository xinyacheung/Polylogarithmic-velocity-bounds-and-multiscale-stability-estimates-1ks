import KS.Stability.JointWalls.StoppedProtectionData
import KS.Stability.JointWalls.ReversePhysicalMother
import KS.Stability.JointWalls.MotherProfileReturn
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
namespace JointWallLeaf
set_option maxHeartbeats 1500000 in
theorem weighted_stopped_mother_reserve {α g κ : ℝ} (hα : 0<α) (hg : 0<g ∧ g<1)
    (hκ₀ : 0≤κ) (hκ : 2*κ<α) (hE : 0<4/3-α-2*κ) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ} (V₀ : ℝ) (n : ℕ)
    (P : JointWallLeaf φ hφ Mc Mm) (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ)
    (cert : ∀ i,ObservedAncestorProtection (j i)) (o₁ o₂ obs tilt E₀ k : ℝ),
    let T := P.duration
    let V := scaleAmplitude V₀ g n
    let B := jointWallPhysicalAncestor j
    let E := fun r => jointWallReceiverMass (B (P.start+r)) (P.lm+P.vm*r) (P.dm+P.em*r) (P.start+r) o₁ o₂ obs tilt
    0<P.start → (∀ t : TimeInterval T,0<affineWall T P.dm P.em t) →
    1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
    (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) → (∀ i,1≤(j i).age) →
    1≤k → k^3=2*V → |tilt|≤k → 0≤E₀ →
    JointWallStoppedProtection j cert P.start T.val P.lm P.dm P.vm P.em obs V k E₀ →
    E 0 (P.V.physicalPath (initialTime T))+(∫ r,(P.weightedMother B o₁ o₂ obs tilt k r)^2 ∂timeMeasure T)/96≤
      E T.val P.g*Real.exp (2*(C+E₀)*k^4*T.val) := by
  obtain ⟨C,m,hC,hm,physical⟩ := joint_wall_reverse_physical_mother hα hg hκ₀ hκ hE
  refine ⟨C,m,hC,hm,?_⟩
  intro φ hφ Mc Mm V₀ n P j cert o₁ o₂ obs tilt E₀ k T V B E hs hd h0 hV wθ cap ages hk amp βcap epos protect
  obtain ⟨collars,domain,background⟩ := protect
  obtain ⟨b,c,hbc⟩ := reverse_lower_coefficients φ hφ P.start hs (affineWall T P.lm P.vm) (affineWall T P.dm P.em) hd P.vm P.em
  have H := physical V₀ n P.V hs hd b c hbc j cert P.lm P.dm o₁ o₂ obs tilt (fun _ => rfl) (fun _ => rfl)
    E₀ k h0 hV wθ cap ages hk amp βcap epos collars domain background
  rw [MeasureTheory.integral_congr_ae (P.weighted_mother_profile_eq B o₁ o₂ obs tilt k)]
  exact H.2
end JointWallLeaf
end KS.Stability
