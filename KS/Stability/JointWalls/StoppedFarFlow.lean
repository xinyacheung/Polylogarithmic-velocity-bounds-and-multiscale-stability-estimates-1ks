import KS.Stability.JointWalls.StoppedSingleTrace
import KS.Stability.JointWalls.WeightedFarCells
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 1300000 in
/-- Propagate each signed weight along the unique reverse suffix of the
actual mother, then recover the adjoint of the full canonical prefix. -/
theorem joint_wall_stopped_far_flow {α g κ : ℝ} (hα : 0<α) (hg : 0<g ∧ g<1)
    (hκ₀ : 0≤κ) (hκ : 2*κ<α) (hE : 0<4/3-α-2*κ) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {N : ℕ}
    (V₀ : ℝ) (n : ℕ) (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ)
    (cert : ∀ i,ObservedAncestorProtection (j i)) (t : Fin (N+1) → ℝ) (T : Fin N → ℝ≥0)
    (M : ℝ) (U : (i : Fin N) → CanonicalWallCell φ hφ (t i.castSucc) (T i) M)
    (L D : ℝ → ℝ) (o u γ k E₀ : ℝ),
    let V := scaleAmplitude V₀ g n
    let B := jointWallPhysicalAncestor j
    let A := fun s => ancestorPhysical (B s) (L s) (D s)+jointWallDriftTilt (L s) (D s) s o u γ
    let F := wallForwardNodes (fun i => (U i).S) (Fin.last N)
    let rate := (C+E₀)*k^4
    1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
    (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) → (∀ i,1≤(j i).age) →
    1≤k → k^3=2*V → |γ|≤k → 0≤E₀ → 0<t 0 → Monotone t →
    (∀ i,t i.castSucc+(T i).val=t i.succ) →
    (∀ i r,r∈Icc 0 (T i).val → let s := t i.castSucc+r
      L s=(U i).l+(U i).v*r ∧ D s=(U i).d+(U i).e*r) →
    (∀ s∈Icc (t 0) (t (Fin.last N)),0<D s) →
    (∀ i,JointWallStoppedProtection j cert (t i.castSucc) (T i).val (U i).l (U i).d (U i).v (U i).e u V k E₀) →
    ∀ q : CellL2,‖ancestorExp (A (t 0)) (F.adjoint q)‖≤
      Real.exp (rate*(t (Fin.last N)-t 0))*‖ancestorExp (A (t (Fin.last N))) q‖ := by
  obtain ⟨C,m,hC,hm,single⟩ := JointWallLeaf.weighted_stopped_single_trace hα hg hκ₀ hκ hE
  refine ⟨C,m,hC,hm,?_⟩
  intro φ hφ N V₀ n j cert t T M U L D o u γ k E₀ V B A F rate h0 hV wθ cap ages hk amp γcap epos start ord clock chart width protect q
  let G := fun i => wallReverseNodes (fun i => (U i).S) i q
  let E := fun i => ‖ancestorExp (A (t i)) (G i)‖^2
  have gt : G (Fin.last N)=q := by simp [G,wallReverseNodes]
  have ga : G 0=F.adjoint q := by
    apply ext_inner_left ℝ
    intro x
    have H := joint_wall_canonical_conservation (fun i => (U i).S) x q (Fin.last N)
    change inner ℝ (F x) (G (Fin.last N))=inner ℝ x (G 0) at H
    rw [gt,←ContinuousLinearMap.adjoint_inner_right] at H
    exact H.symm
  have hr : 0≤rate := mul_nonneg (add_nonneg (zero_le_one.trans hC) epos) (by positivity)
  have leaf (i : Fin N) : E i.castSucc+0≤E i.succ*Real.exp ((2*rate)*(t i.succ-t i.castSucc)) := by
    let P := jointCanonicalLeaf (U i) (U i) 0 (G i.succ)
    have rev : P.V.physicalPath (initialTime P.duration)=G i.castSucc := by
      simpa only [P,G,jointCanonicalLeaf,wallReverseNodes,Fin.reverseInduction_castSucc,ContinuousLinearMap.comp_apply] using (U i).reverse (G i.succ)
    have wd (z : TimeInterval (T i)) : 0<affineWall (T i) (U i).d (U i).e z := by
      change 0<(U i).d+(U i).e*z.val
      rw [←(chart i z.val z.property).2]
      apply width
      exact ⟨by linarith only [ord (Fin.zero_le i.castSucc),z.property.1],
        (add_le_add (le_refl (t i.castSucc)) z.property.2).trans ((clock i).le.trans (ord (Fin.le_last i.succ)))⟩
    have H := single V₀ n P j cert o u γ E₀ k (start.trans_le (ord (Fin.zero_le i.castSucc))) wd h0 hV wθ cap ages hk amp γcap epos (protect i)
    obtain ⟨la,da⟩ := chart i 0 ⟨le_rfl,(T i).property⟩
    obtain ⟨lb,db⟩ := chart i (T i).val ⟨(T i).property,le_rfl⟩
    dsimp only at H la da lb db
    change ‖ancestorExp _ (P.V.physicalPath (initialTime P.duration))‖^2≤‖ancestorExp _ P.g‖^2*Real.exp _ at H
    rw [rev] at H
    let W := fun r => ancestorPhysical (B (t i.castSucc+r)) ((U i).l+(U i).v*r) ((U i).d+(U i).e*r)+jointWallDriftTilt ((U i).l+(U i).v*r) ((U i).d+(U i).e*r) (t i.castSucc+r) o u γ
    have same (r : ℝ) (hr : r∈Icc 0 (T i).val) : W r=A (t i.castSucc+r) := by
      dsimp only [W,A];rw [(chart i r hr).1,(chart i r hr).2]
    change ‖ancestorExp (W 0) (G i.castSucc)‖^2≤‖ancestorExp (W (T i).val) (G i.succ)‖^2*Real.exp (2*(C+E₀)*k^4*(T i).val) at H
    rw [same 0 ⟨le_rfl,(T i).property⟩,same _ ⟨(T i).property,le_rfl⟩,add_zero,clock i] at H
    have dt : (T i).val=t i.succ-t i.castSucc := by linarith only [clock i]
    change E i.castSucc≤E i.succ*Real.exp (2*(C+E₀)*k^4*(T i).val) at H
    rw [dt,show 2*(C+E₀)*k^4=2*rate by dsimp only [rate];ring] at H
    simpa only [add_zero] using H
  have sum := joint_wall_reverse_sum t E (fun _ => 0) (2*rate) (by positivity) ord (fun _ => le_rfl) leaf
  simp only [Finset.sum_const_zero,add_zero] at sum
  dsimp only [E] at sum
  rw [gt,ga] at sum
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp
  have exp₂ (z : ℝ) : Real.exp (rate*z)^2=Real.exp ((2*rate)*z) := by
    rw [sq,←Real.exp_add];congr 1;ring
  rw [mul_pow,exp₂,mul_comm (Real.exp _)]
  exact sum
end KS.Stability