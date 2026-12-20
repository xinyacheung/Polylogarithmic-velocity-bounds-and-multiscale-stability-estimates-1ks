import KS.Stability.JointWalls.StoppedPhysicalReserve
import KS.Stability.JointWalls.WeightedPartition
import KS.Stability.JointWalls.WeightedTubeProfiles
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 1500000 in
/-- Genuine closed receiver reserves and the actual moving commutator on
one canonical partition. The forward reserve is the remaining input. -/
theorem joint_wall_stopped_partition
    {α g κ : ℝ} (hα : 0<α) (hg : 0<g ∧ g<1) (hκ₀ : 0≤κ) (hκ : 2*κ<α) (hE : 0<4/3-α-2*κ) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ} {N : ℕ} (V₀ : ℝ) (n : ℕ) (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ)
    (cert : ∀ i,ObservedAncestorProtection (j i)) (t : Fin (N+1) → ℝ)
    (leaf : Fin N → JointWallLeaf φ hφ Mc Mm) (f g₀ : Fin (N+1) → CellL2)
    (lc dc lm dm : ℝ → ℝ) (ψ : Fin 4 → C(ℝ,ℝ)) (o u w o₁ o₂ β k K1 K2 δ E₀ P Γ : ℝ)
    (x y : CellL2) (F : Fin (N+1) → ℝ),
    let V := scaleAmplitude V₀ g n
    let B := jointWallPhysicalAncestor j
    let G := fun i => jointWallReceiverMass (B (t i)) (lm (t i)) (dm (t i)) (t i) o₁ o₂ u β (g₀ i)
    let pair := jointTubePair lc dc lm dm (ψ 0) o u w
    let X := fun i => ∫ r,((leaf i).weightedChild B r)^2 ∂timeMeasure (leaf i).duration
    let rate := Γ*k^4
    1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
    (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) → (∀ i,1≤(j i).age) →
    1≤k → k^3=2*V → |β|≤k → 0≤E₀ → 2*(C+E₀)≤Γ → 192≤P → 0≤K1 → 0≤K2 →
    Monotone t → (∀ i,(leaf i).start=t i.castSucc ∧ (leaf i).start+(leaf i).duration.val=t i.succ) →
    (∀ i,(leaf i).f=f i.castSucc ∧ (leaf i).W.path (terminalTime (leaf i).duration)=f i.succ) →
    (∀ i,(leaf i).V.physicalPath (initialTime (leaf i).duration)=g₀ i.castSucc ∧ (leaf i).g=g₀ i.succ) →
    (∀ i,(leaf i).TubeGeometry lc dc lm dm ψ o u w o₁ o₂ β k K1 K2 δ) →
    (∀ i,let L := leaf i
      JointWallStoppedProtection j cert L.start L.duration.val L.lm L.dm L.vm L.em u V k E₀) →
    F 0≤‖x‖^2 → 0≤F (Fin.last N) → G (Fin.last N)≤2*‖y‖^2 →
    (∀ i,F i.succ+X i/P≤F i.castSucc*Real.exp (rate*(t i.succ-t i.castSucc))) →
    |pair (t (Fin.last N)) (f (Fin.last N)) (g₀ (Fin.last N))-pair (t 0) (f 0) (g₀ 0)|≤
      P*((6+k)*K1+2*K2)*Real.exp (rate*(t (Fin.last N)-t 0)-δ)*‖x‖*‖y‖ := by
  obtain ⟨C,m,hC,hm,rev⟩ := JointWallLeaf.weighted_stopped_mother_reserve hα hg hκ₀ hκ hE
  refine ⟨C,m,hC,hm,?_⟩
  intro φ hφ Mc Mm N V₀ n j cert t leaf f g₀ lc dc lm dm ψ o u w o₁ o₂ β k K1 K2 δ E₀ P Γ x y F V B G pair X rate h0 hV wθ cap ages hk amp βcap epos hΓ hP h₁ h₂ ord clock fwd rvs geo protect fstart fend recv fstep
  let Y := fun i => ∫ r,((leaf i).weightedMother B o₁ o₂ u β k r)^2 ∂timeMeasure (leaf i).duration
  have K : 0≤(6+k)*K1+2*K2 := by have : 0≤k := zero_le_one.trans hk;positivity
  have gp (i : Fin (N+1)) : 0≤G i := by
    rw [show G i=jointWallReceiverMass (B (t i)) (lm (t i)) (dm (t i)) (t i) o₁ o₂ u β (g₀ i) from rfl,
      joint_wall_receiver_mass_eq (B (t i)) lm dm]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  apply joint_wall_weighted_partition t (fun i => pair (t i) (f i) (g₀ i)) F G X Y rate ((6+k)*K1+2*K2) δ P x y ord K
    (by have : 0≤Γ := (show 0≤2*(C+E₀) by positivity).trans hΓ;dsimp only [rate];positivity) hP (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun _ => integral_nonneg (fun _ => sq_nonneg _)) fend (gp 0) fstart recv fstep
  · intro i
    obtain ⟨hs,hp,hn,chart,_⟩ := geo i
    have H := rev V₀ n (leaf i) j cert o₁ o₂ u β E₀ k hs (fun a => (hp a.val a.property).1)
      h0 hV wθ cap ages hk amp βcap epos (protect i)
    obtain ⟨_,_,l0,d0⟩ := chart 0 ⟨le_rfl,(leaf i).duration.property⟩
    obtain ⟨_,_,lz,dz⟩ := chart (leaf i).duration.val ⟨(leaf i).duration.property,le_rfl⟩
    dsimp only at H
    change lm ((leaf i).start+0)=(leaf i).lm+(leaf i).vm*0 at l0
    change dm ((leaf i).start+0)=(leaf i).dm+(leaf i).em*0 at d0
    change lm ((leaf i).start+(leaf i).duration.val)=(leaf i).lm+(leaf i).vm*(leaf i).duration.val at lz
    change dm ((leaf i).start+(leaf i).duration.val)=(leaf i).dm+(leaf i).em*(leaf i).duration.val at dz
    rw [←l0,←d0,←lz,←dz,add_zero,(rvs i).1,(rvs i).2,(clock i).2,(clock i).1] at H
    have du : (leaf i).duration.val=t i.succ-t i.castSucc := by linarith only [(clock i).1,(clock i).2]
    change G i.castSucc+Y i/96≤G i.succ*Real.exp (2*(C+E₀)*k^4*(leaf i).duration.val) at H
    rw [du] at H
    exact H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hΓ (by positivity : 0≤k^4)) (sub_nonneg.mpr (ord (Fin.castSucc_le_succ i))))) (gp i.succ))
  · intro i
    obtain ⟨_,hp,_⟩ := geo i
    obtain ⟨mx,my⟩ := (leaf i).weighted_tube_profiles j o₁ o₂ u β k (fun z => hp z.val z.property)
    have H := (leaf i).weighted_tube_endpoint B lc dc lm dm ψ o u w o₁ o₂ β k K1 K2 δ (geo i) mx my
    dsimp only at H
    have eqpair {t₁ t₂ : ℝ} {a b c d : CellL2} (ht : t₁=t₂) (hx : a=b) (hy : c=d) : pair t₁ a c = pair t₂ b d := by cases ht;cases hx;cases hy;rfl
    have rhs := eqpair (clock i).2 (fwd i).2 (rvs i).2
    have lhs := eqpair (clock i).1 (fwd i).1 (rvs i).1
    change |pair _ _ _-pair _ _ _|≤_ at H
    rw [rhs,lhs] at H
    exact H
end KS.Stability
