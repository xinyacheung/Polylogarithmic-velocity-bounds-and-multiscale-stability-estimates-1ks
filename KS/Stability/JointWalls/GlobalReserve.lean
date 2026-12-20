import KS.Stability.JointWalls.GraphReserve
import KS.Stability.JointWalls.WeightedSum
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ}
/-- Sum both directional energy inequalities along the same chronological
leaves that carry the shell pairing. No internal node has a support
assumption on the reverse datum. -/
theorem joint_wall_global_reserve {n : ℕ} (leaf : Fin n → JointWallLeaf φ hφ Mc Mm)
    (time : Fin (n+1) → ℝ) (f g : Fin (n+1) → CellL2)
    (L R : ℝ → ℝ) (o₁ o₂ u κ k : ℝ) (hk : 1≤k) (hκ : |κ|≤k) (ord : Monotone time)
    (clock : ∀ i,(leaf i).start=time i.castSucc ∧ (leaf i).start+(leaf i).duration.val=time i.succ)
    (forward : ∀ i,(leaf i).f=f i.castSucc ∧ (leaf i).W.path (terminalTime (leaf i).duration)=f i.succ)
    (reverse : ∀ i,(leaf i).V.physicalPath (initialTime (leaf i).duration)=g i.castSucc ∧ (leaf i).g=g i.succ)
    (pos : ∀ i,0<(leaf i).start)
    (width : ∀ i,let P := leaf i; ∀ t,0<affineWall P.duration P.dc P.ec t ∧ 0<affineWall P.duration P.dm P.em t)
    (charts : ∀ i,let P := leaf i; L P.start=P.lm ∧ R P.start-L P.start=P.dm ∧
      L (P.start+P.duration.val)=P.lm+P.vm*P.duration.val ∧
      R (P.start+P.duration.val)-L (P.start+P.duration.val)=P.dm+P.em*P.duration.val)
    (speed : ∀ i,let P := leaf i; ∀ t : TimeInterval P.duration,∀ y : Icc (0:ℝ) 1,
      let cap := fun l d v e => |physicalKSHeightSlope φ hφ (P.start+t.val)
        (affineWall P.duration l v t+affineWall P.duration d e t*y.val)-u|≤k^3
      cap P.lc P.dc P.vc P.ec ∧ cap P.lm P.dm P.vm P.em)
    (G : ℝ) (recv : motherEndpointEnergy L R o₁ o₂ u κ (time (Fin.last n)) (g (Fin.last n))≤2*G^2) :
    let rate := 129*k^4*(time (Fin.last n)-time 0)
    (∑ i,(leaf i).child)≤39*‖f 0‖^2*Real.exp rate ∧
    (∑ i,(leaf i).mother o₁ o₂ u κ k)≤156*G^2*Real.exp rate := by
  intro rate
  let E := fun i => motherEndpointEnergy L R o₁ o₂ u κ (time i) (g i)
  have dur (i : Fin n) : (leaf i).duration.val=time i.succ-time i.castSucc := by
    linarith only [(clock i).1,(clock i).2]
  have F := joint_wall_forward_sum time (fun i => ‖f i‖^2) (fun i => (leaf i).child/39)
    (129*k^4) (by positivity) ord (fun i => div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by norm_num)) (by
      intro i
      have H := (leaf i).child_with_endpoint u k (pos i) hk (fun t => (width i t).1) (fun t y => (speed i t y).1)
      rw [(forward i).2,(forward i).1,dur i] at H
      exact H)
  have M := joint_wall_reverse_sum time E (fun i => (leaf i).mother o₁ o₂ u κ k/78)
    (129*k^4) (by positivity) ord (fun i => div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by norm_num)) (by
      intro i
      obtain ⟨hl,hd,hl',hd'⟩ := charts i
      have H := physical_mother_leaf_reserve (leaf i).V L R (pos i) hl hd hl' hd'
        (fun t => (width i t).2) o₁ o₂ u κ k hk hκ (fun t y => (speed i t y).2)
      change motherEndpointEnergy L R o₁ o₂ u κ (leaf i).start ((leaf i).V.physicalPath (initialTime (leaf i).duration))+
        (leaf i).mother o₁ o₂ u κ k/78≤motherEndpointEnergy L R o₁ o₂ u κ ((leaf i).start+(leaf i).duration.val) (leaf i).g*Real.exp (129*k^4*(leaf i).duration.val) at H
      rw [(reverse i).1,(reverse i).2,(clock i).2,(clock i).1,dur i] at H
      exact H)
  have en : 0≤E 0 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have termin := mul_le_mul_of_nonneg_right recv (Real.exp_pos rate).le
  change _≤E (Fin.last n)*Real.exp rate at M
  change E (Fin.last n)*Real.exp rate≤_ at termin
  rw [←Finset.sum_div] at F M
  exact ⟨by linarith only [F,sq_nonneg ‖f (Fin.last n)‖],by linarith only [M,termin,en]⟩
end KS.Stability