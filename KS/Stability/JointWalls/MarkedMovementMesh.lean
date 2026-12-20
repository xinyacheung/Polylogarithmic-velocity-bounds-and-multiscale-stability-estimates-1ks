import KS.Stability.JointWalls.MarkedClock
import KS.Stability.JointWalls.SmallMovementMesh
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The same finite family is refined by every required descendant time
cut and by the absolute displacement budget, simultaneously. -/
theorem joint_wall_marked_movement_mesh {m q : ℕ} (L R : Fin m → ℝ → ℝ)
    (coarse : Fin (q+1) → ℝ) (ord : Monotone coarse) {ρ : ℝ} (rp : 0<ρ)
    (covers : ∀ i,WallCover (L i) (R i) (coarse 0) (coarse (Fin.last q))) :
    ∃ (n : ℕ) (t : Fin (n+1) → ℝ) (cut : Fin (q+1) → Fin (n+1)),
      t 0=coarse 0 ∧ t (Fin.last n)=coarse (Fin.last q) ∧ Monotone t ∧
      cut 0=0 ∧ Monotone cut ∧ (∀ i,t (cut i)=coarse i) ∧
      ∀ j (i : Fin n),∃ p v a e : ℝ,|v| * (t i.succ-t i.castSucc)≤ρ ∧ |e| * (t i.succ-t i.castSucc)≤ρ ∧
        ∀ s∈Icc (t i.castSucc) (t i.succ),L j s=p+v*s ∧ R j s=a+e*s := by
  let E:=fun x y : ℝ=>∀ j,∃ p v a e : ℝ,|v| * (y-x)≤ρ ∧ |e| * (y-x)≤ρ ∧ ∀ s∈Icc x y,L j s=p+v*s ∧ R j s=a+e*s
  obtain ⟨n,t,cut,st,en,mono,c0,cm,cs,edge⟩:=joint_wall_refine_marked_clock coarse ord E (fun i=>by
    obtain ⟨n,z,start,last,zord,aff⟩:=joint_wall_small_movement_mesh L R (ord (Fin.castSucc_le_succ i)) rp
      (fun j=>(covers j).onInterval (ord (Fin.zero_le _)) (ord (Fin.castSucc_le_succ i)) (ord (Fin.le_last _)))
    exact ⟨n,z,start,last,zord,fun k j=>aff j k⟩)
  exact ⟨n,t,cut,st,en,mono,c0,cm,cs,fun j i=>edge i j⟩
end KS.Stability