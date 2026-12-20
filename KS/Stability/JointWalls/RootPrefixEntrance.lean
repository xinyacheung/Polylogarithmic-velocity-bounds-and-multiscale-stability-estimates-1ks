import KS.Stability.JointWalls.CanonicalFlow
import KS.Stability.JointWalls.PhysicalRootEntrance
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The selected entrance prefix of the actual static grid receives one
rough evolution estimate, also when the prefix is empty. -/
theorem joint_wall_root_prefix_entrance {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {derivCap : ℝ} {n : ℕ}
    (t : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0)
    (U : (i : Fin n) → CanonicalWallCell φ hφ (t i.castSucc) (T i) derivCap)
    (l D u M d J : ℝ) (cut : Fin (n+1)) (hD : 0<D) (ha : 0<t 0) (ord : Monotone t)
    (clock : ∀ i,t i.castSucc+(T i).val=t i.succ)
    (static : ∀ i,(U i).l=l ∧ (U i).d=D ∧ (U i).v=0 ∧ (U i).e=0)
    (hM : 1≤M) (hJ : 0≤J) (amp : ∀ s∈Icc (t 0) (t cut),∀ x∈Icc l (l+D),|physicalKSHeightSlope φ hφ s x-u|≤M)
    (duration : t cut-t 0≤J*M^(d+2)) :
    ‖wallForwardNodes (fun i=>(U i).S) cut‖≤Real.exp (129/2*J*M^(d+10/3)) := by
  let S := wallForwardNodes (fun i=>(U i).S)
  let L : ℝ → ℝ := fun _=>l
  let width : ℝ → ℝ := fun _=>D
  have leaf (i : Fin n) : WallFlow φ hφ derivCap L (fun s=>L s+width s) (t i.castSucc) (t i.succ) (U i).S := by
    obtain ⟨hl,hd,hv,he⟩ := static i
    apply (U i).wallFlow L width _ (ord (Fin.castSucc_le_succ i)) (clock i) (ha.trans_le (ord (Fin.zero_le _)))
    · intro z
      simpa only [affineWall,ContinuousMap.coe_mk,hd,he,zero_mul,add_zero] using hD
    · intro r hr
      constructor <;> simp only [L,width,hl,hd,hv,he,zero_mul,add_zero]
  have chain (j : Fin (n+1)) : j≠0 → WallFlow φ hφ derivCap L (fun s=>L s+width s) (t 0) (t j) (S j) := by
    induction j using Fin.induction with
    | zero => exact fun h=>(h rfl).elim
    | succ i ih =>
      intro _
      change WallFlow _ _ _ _ _ _ _ ((U i).S.comp (S i.castSucc))
      by_cases h : i.castSucc=0
      · have unit : S i.castSucc=ContinuousLinearMap.id ℝ CellL2 := by simp [S,h,wallForwardNodes]
        rw [unit,ContinuousLinearMap.comp_id]
        simpa only [h] using leaf i
      · exact .join (ih h) (leaf i)
  by_cases zero : cut=0
  · subst cut
    have unit : S 0=ContinuousLinearMap.id ℝ CellL2 := rfl
    change ‖S 0‖≤_
    rw [unit]
    exact (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=CellL2)).trans (Real.one_le_exp (by positivity))
  · exact joint_wall_physical_root_entrance (chain cut zero) u M d J ha (ord (Fin.zero_le _)) hM hJ
      (fun s hs=>by change l<l+D;linarith) amp duration
end KS.Stability