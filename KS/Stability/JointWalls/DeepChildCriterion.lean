import KS.Stability.JointWalls.PhysicalReceiverWindow
import KS.Stability.JointWalls.ChosenPairAlternative
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform physical rate required only when the complete clamped receiver
lies inside the deep region of its last true layer. -/
def JointWallDeepReceiverRate {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V : ℕ → ℝ) (a : ℕ) (d α κ h rate : ℝ) : Prop :=
  ∀ w : JointWallPhysicalReceiverWindow φ hφ V a d α,w.b-w.a=h →
    (∀ s∈Ioo w.a w.b,∀ x∈Ioo (w.L s) (w.L s+w.D s),let j:=(w.history (Fin.last a)).layer
      j.age*(V a)^(2-κ)/2≤j.bareObservation 0 0 s x) →
    ∀ G : JointWallPhysicalReceiverGrid w,‖G.flow‖≤Real.exp (rate*(w.b-w.a))

/-- The clamped deep child itself is one qualifying receiver for the
deep-channel rate; it retains the mother's ancestry without adding a layer. -/
theorem joint_wall_deep_child_criterion {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {V : ℕ → ℝ} {a f n : ℕ} {d α : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ V a d α)
    (L D : Fin f → ℝ → ℝ) (mom : Fin f) (base vm ℓ k κ rate h : ℝ) (ix : ℤ)
    (Q : StoppedGridPair φ hφ L D mom w.a w.b base vm ℓ k ix)
    (t : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0) (der : ℝ)
    (U : (i : Fin n) → CanonicalWallCell φ hφ (t i.castSucc) (T i) der)
    (lm : L mom=w.L) (dm : D mom=w.D)
    (shape : WallCover (L Q.child) (fun s=>L Q.child s+D Q.child s) w.a w.b ∧
      Convex ℝ (jointWallInteriorOn w.a w.b (L Q.child) (fun s=>L Q.child s+D Q.child s)))
    (wide : ∀ s∈Icc w.a w.b,0<D Q.child s)
    (st : t 0=w.a) (en : t (Fin.last n)=w.b) (ord : Monotone t) (clock : ∀ i,t i.castSucc+(T i).val=t i.succ)
    (charts : ∀ i,|(U i).v| * (T i).val≤1 ∧ |(U i).v+(U i).e| * (T i).val≤1 ∧ ∀ r∈Icc (0:ℝ) (T i).val,
      L Q.child (t i.castSucc+r)=(U i).l+(U i).v*r ∧ D Q.child (t i.castSucc+r)=(U i).d+(U i).e*r)
    (dur : w.b-w.a=h)
    (deep : ∀ s∈Icc w.a w.b,∀ x∈Icc (L Q.child s) (L Q.child s+D Q.child s),let j:=(w.history (Fin.last a)).layer
      j.age*(V a)^(2-κ)/2≤j.bareObservation 0 0 s x)
    (pay : JointWallDeepReceiverRate (φ:=φ) (hφ:=hφ) V a d α κ h rate) :
    let B:=fun s=>ancestorPhysical (jointWallPhysicalAncestor (fun i=>(w.history i).layer) s) (L Q.child s) (D Q.child s)
    ‖jointWallConjugatedFlow (B w.a) (B w.b) (wallForwardNodes (fun i=>(U i).S) (Fin.last n))‖≤Real.exp (rate*(w.b-w.a)) := by
  let c : JointWallPhysicalReceiverWindow φ hφ V a d α:=
    {history:=w.history,a:=w.a,b:=w.b,L:=L Q.child,D:=D Q.child,start:=w.start,ordered:=w.ordered,
     cover:=shape.1,hull:=shape.2,wide:=wide,time:=w.time,space:=by
       intro i s hs x hx
       have loc:=(joint_wall_pair_inheritance L D mom Q hs hx).1
       rw [lm,dm] at loc;exact w.space i s hs x loc}
  let G : JointWallPhysicalReceiverGrid c:=
    {n:=n,t:=t,T:=T,der:=der,U:=U,first:=st,last:=en,ord:=ord,clock:=clock,charts:=fun i=>(charts i).2.2,
     small:=fun i=>⟨(charts i).1,(charts i).2.1⟩}
  exact pay c dur (fun s hs x hx=>deep s ⟨hs.1.le,hs.2.le⟩ x ⟨hx.1.le,hx.2.le⟩) G
end KS.Stability