import KS.Stability.Estimates.PiecewiseChildJetDissipation
import KS.Stability.Estimates.PiecewiseMotherReceiver
import KS.Stability.PhysicalSpace.ActualMovingEndpointRate
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
structure JointWallLeaf (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (Mc Mm : ℝ) where
  start : ℝ
  duration : ℝ≥0
  lc : ℝ
  dc : ℝ
  vc : ℝ
  ec : ℝ
  lm : ℝ
  dm : ℝ
  vm : ℝ
  em : ℝ
  f : CellL2
  g : CellL2
  W : ClampedEvolution φ hφ start (affineWall duration lc vc) (affineWall duration dc ec) vc ec Mc f
  V : ReverseClampedEvolution φ hφ start (affineWall duration lm vm) (affineWall duration dm em) vm em Mm g

variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ}
namespace JointWallLeaf
noncomputable def child (P : JointWallLeaf φ hφ Mc Mm) : ℝ :=
  let θ := projIcc 0 P.duration.val P.duration.property
  ∫ r,(childJetNorm (affineWall P.duration P.dc P.ec (θ r)) (P.W.path (θ r))
    (cellVolterra (P.W.curvature r)) (P.W.curvature r))^2 ∂timeMeasure P.duration
noncomputable def mother (P : JointWallLeaf φ hφ Mc Mm) (o₁ o₂ u κ k : ℝ) : ℝ :=
  physicalMotherIntegral P.V o₁ o₂ u κ k
end JointWallLeaf
/-- Each cut carries a single child state and a single mother state. The
absolute-coordinate pairing is evaluated on those same states from both sides. -/
theorem joint_wall_partition {n : ℕ} (leaf : Fin n → JointWallLeaf φ hφ Mc Mm)
    (time : Fin (n+1) → ℝ) (f g : Fin (n+1) → CellL2)
    (pair : ℝ → CellL2 → CellL2 → ℝ) (o₁ o₂ u κ k C : ℝ) (hC : 0≤C)
    (clock : ∀ i,(leaf i).start=time i.castSucc ∧ (leaf i).start+(leaf i).duration.val=time i.succ)
    (forward : ∀ i,(leaf i).f=f i.castSucc ∧ (leaf i).W.path (terminalTime (leaf i).duration)=f i.succ)
    (reverse : ∀ i,(leaf i).V.physicalPath (initialTime (leaf i).duration)=g i.castSucc ∧ (leaf i).g=g i.succ)
    (shell : ∀ i, let P := leaf i
      |pair (P.start+P.duration.val) (P.W.path (terminalTime P.duration)) P.g-
        pair P.start P.f (P.V.physicalPath (initialTime P.duration))|≤
        C*(Real.sqrt P.child*Real.sqrt (P.mother o₁ o₂ u κ k))) :
    |pair (time (Fin.last n)) (f (Fin.last n)) (g (Fin.last n))-pair (time 0) (f 0) (g 0)|≤
      C*(Real.sqrt (∑ i,(leaf i).child)*Real.sqrt (∑ i,(leaf i).mother o₁ o₂ u κ k)) := by
  let E := fun i => pair (time i) (f i) (g i)
  have tel (m : ℕ) (h : Fin (m+1) → ℝ) :
      ∑ i : Fin m,(h i.succ-h i.castSucc)=h (Fin.last m)-h 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have H := ih (fun i => h i.castSucc)
      change (∑ i : Fin m,(h i.succ.castSucc-h i.castSucc.castSucc))+
        (h (Fin.last (m+1))-h (Fin.last m).castSucc)=_
      rw [H,Fin.castSucc_zero]; ring
  have B (i : Fin n) : |E i.succ-E i.castSucc|≤C*(Real.sqrt (leaf i).child*Real.sqrt ((leaf i).mother o₁ o₂ u κ k)) := by
    have H := shell i
    dsimp only at H
    rw [(forward i).2,(reverse i).1,(forward i).1,(reverse i).2,(clock i).2,(clock i).1] at H
    exact H
  change |E (Fin.last n)-E 0|≤_
  rw [←tel n E]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (fun i _ => B i)).trans
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  exact Real.sum_sqrt_mul_sqrt_le _ (fun i => integral_nonneg (fun _ => sq_nonneg _))
    (fun i => integral_nonneg (fun _ => sq_nonneg _))
end KS.Stability