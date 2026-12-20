import KS.Stability.JointWalls.PhysicalEndpointMass
import KS.Stability.JointWalls.PhysicalTerminalRate
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The base window is an actual clamped propagation under the inherited
finite physical observation. The input is the physical forward energy
with its original three spatial slots, uniformly capped by the stop. -/
def JointWallTerminalWindow {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (X : WallOp) (H m Γ P : ℝ) : Prop :=
  ∃ (n a : ℕ) (j : Fin a → PhysicalFiniteHeightLayer φ hφ)
    (t : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0) (M : ℝ)
    (U : (i : Fin n) → CanonicalWallCell φ hφ (t i.castSucc) (T i) M)
    (L D : ℝ → ℝ) (k : ℝ),
    let Anc := jointWallPhysicalAncestor j
    let A := fun i => ancestorPhysical (Anc (t i)) (L (t i)) (D (t i))
    let S := wallForwardNodes (fun i => (U i).S)
    let e := Fin.last n
    X=jointWallConjugatedFlow (A 0) (A e) (S e) ∧ t e-t 0=H ∧ Monotone t ∧ 0≤k ∧ k^3≤2*m ∧
    (∀ i,t i.castSucc+(T i).val=t i.succ) ∧
    (∀ i r,r∈Icc 0 (T i).val → L (t i.castSucc+r)=(U i).l+(U i).v*r ∧ D (t i.castSucc+r)=(U i).d+(U i).e*r) ∧
    (∀ s∈Icc (t 0) (t e),0<D s) ∧
    ∀ x : CellL2,let y := fun i => S i (ancestorExp (A 0) x)
      let E := fun i => ‖ancestorExp (-(A i)) (y i)‖^2
      ∀ i : Fin n,let leaf := jointCanonicalLeaf (U i) (U i) (y i.castSucc) 0
        E i.succ+(∫ r,(leaf.weightedChild Anc r)^2 ∂timeMeasure (T i))/P≤E i.castSucc*Real.exp (Γ*k^4*(t i.succ-t i.castSucc))

theorem joint_wall_terminal_window_price {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (X : WallOp) (H m Γ P : ℝ) (gpos : 0≤Γ) (pref : 0≤P)
    (input : JointWallTerminalWindow (φ:=φ) (hφ:=hφ) X H m Γ P) :
    ‖X‖≤Real.exp (Γ*(2*m)^(4/3:ℝ)/2*H) := by
  obtain ⟨n,a,j,t,T,M,U,L,D,k,root,time,ord,hk,cap,_clock,_charts,_wide,data⟩ := input
  have B := joint_wall_physical_terminal_rate t T M U L D (jointWallPhysicalAncestor j) k m Γ P ord hk cap gpos pref data
  rw [root,←time]
  exact B

end KS.Stability
