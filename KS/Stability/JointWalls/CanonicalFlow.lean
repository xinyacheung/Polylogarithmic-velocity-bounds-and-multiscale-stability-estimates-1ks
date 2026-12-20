import KS.Stability.JointWalls.CanonicalSteps
import KS.Stability.Clamped.WallLeaf
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {M s : ℝ} {T : ℝ≥0}
theorem CanonicalWallCell.identifies (U : CanonicalWallCell φ hφ s T M) (hs : 0<s)
    (wide : ∀ t,0<affineWall T U.d U.e t) (f : CellL2)
    (W : ClampedEvolution φ hφ s (affineWall T U.l U.v) (affineWall T U.d U.e) U.v U.e M f) :
    U.S f=W.path (terminalTime T) := by
  apply ext_inner_right ℝ
  intro g
  rw [←U.forward f]
  exact (actual_clamped_pair_conserved φ hφ s hs _ _ wide U.v U.e M f g (U.W f) (U.V g)).trans
    (actual_clamped_pair_conserved φ hφ s hs _ _ wide U.v U.e M f g W (U.V g)).symm

theorem CanonicalWallCell.wallFlow (U : CanonicalWallCell φ hφ s T M) (L D : ℝ → ℝ)
    (b : ℝ) (ab : s≤b) (clock : s+T.val=b) (hs : 0<s)
    (wide : ∀ t,0<affineWall T U.d U.e t)
    (charts : ∀ r∈Icc 0 T.val,L (s+r)=U.l+U.v*r ∧ D (s+r)=U.d+U.e*r) :
    WallFlow φ hφ M L (fun t => L t+D t) s b U.S := by
  have asTime : T=(⟨b-s,sub_nonneg.mpr ab⟩ : ℝ≥0) := Subtype.ext (by linarith only [clock])
  subst T
  let T : ℝ≥0 := ⟨b-s,sub_nonneg.mpr ab⟩
  let p := U.l-U.v*s
  let q := U.l+U.d-(U.v+U.e)*s
  have h (t : ℝ) (ht : t∈Icc s b) := charts (t-s) ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 s⟩
  refine WallFlow.leaf ab p U.v q (U.v+U.e) ?_ ?_ U.S ?_
  · intro t ht
    have H := (h t ht).1
    rw [show s+(t-s)=t by ring] at H
    dsimp only [p]
    linarith only [H]
  · intro t ht
    obtain ⟨A,B⟩ := h t ht
    rw [show s+(t-s)=t by ring] at A B
    dsimp only [q]
    linarith only [A,B]
  · have L0 : wallLine (T := T) s p U.v=affineWall T U.l U.v := by
      ext t; change (U.l-U.v*s)+U.v*(s+t.val)=U.l+U.v*t.val; ring
    have D0 : wallLine (T := T) s q (U.v+U.e)-wallLine (T := T) s p U.v=affineWall T U.d U.e := by
      ext t; change (U.l+U.d-(U.v+U.e)*s+(U.v+U.e)*(s+t.val))-(U.l-U.v*s+U.v*(s+t.val))=U.d+U.e*t.val; ring
    dsimp only []
    rw [D0,L0,show U.v+U.e-U.v=U.e by ring]
    exact fun f => ⟨⟨U.W f⟩,U.identifies hs wide f⟩

/-- Identify the canonical forward product with the project's wall-flow
graph, so previously proved far-cell estimates consume this exact map. -/
theorem joint_wall_canonical_flow {n : ℕ} (time : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0)
    (U : (i : Fin n) → CanonicalWallCell φ hφ (time i.castSucc) (T i) M) (L D : ℝ → ℝ)
    (ha : 0<time 0) (dt : time 0<time (Fin.last n)) (ord : Monotone time)
    (clock : ∀ i,time i.castSucc+(T i).val=time i.succ)
    (wide : ∀ i t,0<affineWall (T i) (U i).d (U i).e t)
    (charts : ∀ i r,r∈Icc 0 (T i).val → L (time i.castSucc+r)=(U i).l+(U i).v*r ∧
      D (time i.castSucc+r)=(U i).d+(U i).e*r) :
    WallFlow φ hφ M L (fun t => L t+D t) (time 0) (time (Fin.last n))
      (wallForwardNodes (fun i => (U i).S) (Fin.last n)) := by
  let F := wallForwardNodes (fun i => (U i).S)
  have leaf (i : Fin n) := (U i).wallFlow L D (time i.succ) (ord (Fin.castSucc_le_succ i)) (clock i)
    (ha.trans_le (ord (Fin.zero_le _))) (wide i) (charts i)
  have H (j : Fin (n+1)) : j≠0 → WallFlow φ hφ M L (fun t => L t+D t) (time 0) (time j) (F j) := by
    induction j using Fin.induction with
    | zero => exact fun h => (h rfl).elim
    | succ i ih =>
      intro _
      have ss : F i.succ=(U i).S.comp (F i.castSucc) := by simp only [F,wallForwardNodes,Fin.induction_succ]
      rw [ss]
      by_cases h : i.castSucc=0
      · have idn : F i.castSucc=ContinuousLinearMap.id ℝ CellL2 := by simp [h,F,wallForwardNodes]
        rw [idn,ContinuousLinearMap.comp_id]
        simpa only [h] using leaf i
      · exact .join (ih h) (leaf i)
  exact H _ (fun h => (lt_irrefl _ (h ▸ dt)))
end KS.Stability