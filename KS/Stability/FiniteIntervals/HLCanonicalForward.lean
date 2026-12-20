import KS.Stability.FiniteIntervals.HLActualForwardReserve
import KS.Stability.JointWalls.TerminalWindowData
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The selected son's canonical propagator supplies the exact signed
forward term required by the mixed-node and terminal-window definitions. -/
theorem finite_HL_canonical_forward {κ D α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) (ha : 0<α) :
    ∃ Γ₀ m : ℝ,0≤Γ₀ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ} {N : ℕ},
    ∀ (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ/2000)
    ∀ (p : (i : Fin (n+1)) → HLProtectedReceiver φ hφ (A i.val) D α)
    (t : Fin (N+1) → ℝ) (T : Fin N → ℝ≥0)
    (U : (i : Fin N) → CanonicalWallCell φ hφ (t i.castSucc) (T i) Mc)
    (M : (i : Fin N) → CanonicalWallCell φ hφ (t i.castSucc) (T i) Mm)
    (lc dc : ℝ → ℝ) (obs k pref Γ : ℝ),
    let Anc:=jointWallPhysicalAncestor (fun i=>(p i).layer)
    let B:=fun i=>ancestorPhysical (Anc (t i)) (lc (t i)) (dc (t i))
    let S:=wallForwardNodes (fun i=>(U i).S)
    1≤V₀ → m≤A n → 1≤k → k^3=2*A n → 192≤pref → Γ₀≤Γ →
    |(p (Fin.last n)).layer.speed-obs|≤A n → Monotone t → 0<t 0 →
    (∀ i,t i.castSucc+(T i).val=t i.succ) →
    (∀ i r,r∈Icc 0 (T i).val →
      lc (t i.castSucc+r)=(U i).l+(U i).v*r ∧ dc (t i.castSucc+r)=(U i).d+(U i).e*r ∧
      0<(U i).d+(U i).e*r ∧ 0<(M i).d+(M i).e*r ∧ (M i).l+(M i).v*r≤(U i).l+(U i).v*r ∧
      (U i).l+(U i).v*r+((U i).d+(U i).e*r)≤(M i).l+(M i).v*r+((M i).d+(M i).e*r)) →
    (∀ i, |(M i).v| * (T i).val≤1 ∧ |(M i).v+(M i).e| * (T i).val≤1) →
    (∀ i t',t'∈Icc (t 0) (t (Fin.last N)) → t'∈Icc (p i).start (p i).finish) →
    (∀ i j r,r∈Icc 0 (T i).val → ∀ x∈Icc ((M i).l+(M i).v*r) ((M i).l+(M i).v*r+((M i).d+(M i).e*r)),
       |x-(p j).center (t i.castSucc+r)|≤3*(p j).width) →
    ∀ x : CellL2,let y:=fun i=>S i (ancestorExp (B 0) x)
    let E:=fun i=>‖ancestorExp (-(B i)) (y i)‖^2
    ∀ i : Fin N,let leaf:=jointCanonicalLeaf (U i) (M i) (y i.castSucc) 0
      E i.succ+(∫ r,(leaf.weightedChild Anc r)^2 ∂timeMeasure (T i))/pref≤
        E i.castSucc*Real.exp (Γ*k^4*(t i.succ-t i.castSucc)) := by
  obtain ⟨Γ₀,m,gp,hm,go⟩:=finite_HL_actual_forward_reserve hk hk₁ D1 budget ha
  refine ⟨Γ₀,m,gp,hm,?_⟩
  intro φ hφ Mc Mm N V₀ n A p t T U M lc dc obs k pref Γ Anc B S V1 active k1 cube pref0 price near ord pos clock charts small times strip
    x y E
  let leaf:=fun i : Fin N=>jointCanonicalLeaf (U i) (M i) (y i.castSucc) 0
  have trace (i : Fin N) : (leaf i).f=y i.castSucc ∧ (leaf i).W.path (terminalTime (leaf i).duration)=y i.succ :=
    ⟨rfl,by simpa only [leaf,jointCanonicalLeaf,y,S,wallForwardNodes,Fin.induction_succ,ContinuousLinearMap.comp_apply] using
      (U i).forward (y i.castSucc)⟩
  exact (go V₀ n p t leaf y lc dc obs k pref Γ V1 active k1 cube pref0 price near ord pos
    (fun i=>⟨rfl,clock i⟩) trace charts small times strip).2
end KS.Stability
