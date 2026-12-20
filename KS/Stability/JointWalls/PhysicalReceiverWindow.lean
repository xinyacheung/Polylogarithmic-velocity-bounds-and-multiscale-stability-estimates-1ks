import KS.Stability.JointWalls.TrueMotherFamily
import KS.Stability.JointWalls.PhysicalChildSlices
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Geometric data carried by an actual root or descendant. The history
can be read at every closed time and on the entire current receiver. -/
structure JointWallPhysicalReceiverWindow (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (V : ℕ → ℝ) (n : ℕ) (d α : ℝ) where
  history : (i : Fin (n+1)) → HLProtectedReceiver φ hφ (V i.val) d α
  a : ℝ
  b : ℝ
  L : ℝ → ℝ
  D : ℝ → ℝ
  start : 0<a
  ordered : a≤b
  cover : WallCover L (fun s=>L s+D s) a b
  hull : Convex ℝ (jointWallInteriorOn a b L (fun s=>L s+D s))
  wide : ∀ s∈Icc a b,0<D s
  time : ∀ i,Icc a b⊆Icc (history i).start (history i).finish
  space : ∀ i s,s∈Icc a b → ∀ x∈Icc (L s) (L s+D s), |x-(history i).center s|≤3*(history i).width

/-- A canonical grid of exactly the named receiver, with its endpoint
conjugation determined by the true full ancestry. -/
structure JointWallPhysicalReceiverGrid {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {V : ℕ → ℝ} {a : ℕ} {d α : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ V a d α) where
  n : ℕ
  t : Fin (n+1) → ℝ
  T : Fin n → ℝ≥0
  der : ℝ
  U : (i : Fin n) → CanonicalWallCell φ hφ (t i.castSucc) (T i) der
  first : t 0=w.a
  last : t (Fin.last n)=w.b
  ord : Monotone t
  clock : ∀ i,t i.castSucc+(T i).val=t i.succ
  charts : ∀ i r,r∈Icc 0 (T i).val → w.L (t i.castSucc+r)=(U i).l+(U i).v*r ∧ w.D (t i.castSucc+r)=(U i).d+(U i).e*r
  small : ∀ i,|(U i).v| * (T i).val≤1 ∧ |(U i).v+(U i).e| * (T i).val≤1

noncomputable def JointWallPhysicalReceiverGrid.flow {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {V : ℕ → ℝ} {a : ℕ} {d α : ℝ} {w : JointWallPhysicalReceiverWindow φ hφ V a d α}
    (G : JointWallPhysicalReceiverGrid w) : WallOp :=
  let B:=fun s=>ancestorPhysical (jointWallPhysicalAncestor (fun i=>(w.history i).layer) s) (w.L s) (w.D s)
  jointWallConjugatedFlow (B w.a) (B w.b) (wallForwardNodes (fun i=>(G.U i).S) (Fin.last G.n))
end KS.Stability