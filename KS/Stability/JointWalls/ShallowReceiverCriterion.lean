import KS.Stability.JointWalls.AppendedReceiverWindow
import KS.Stability.JointWalls.AugmentedChildCriterion
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 850000 in
/-- The selected true shallow receiver, its existing canonical cells and
the induction on full windows furnish the native child-slices alternative.
The terminal fragment is priced by the actual physical terminal inequality. -/
theorem joint_wall_shallow_receiver_criterion {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (ha : 0<α) :
    ∃ Γ₀ m : ℝ,0≤Γ₀ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {a f n z : ℕ},
    ∀ V₀,let V:=scaleAmplitude V₀ (κ/2000)
    ∀ (w : JointWallPhysicalReceiverWindow φ hφ V a d α)
    (L D : Fin f → ℝ → ℝ) (mom : Fin f) (base vm ℓ k : ℝ) (ix : ℤ)
    (Q : StoppedGridPair φ hφ L D mom w.a w.b base vm ℓ k ix)
    (c : HLProtectedReceiver φ hφ (V (a+1)) d α)
    (t : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0) (der : ℝ)
    (U : (i : Fin n) → CanonicalWallCell φ hφ (t i.castSucc) (T i) der)
    (cut : Fin (z+1) → Fin (n+1)) (h rate pref Γ kChild parent : ℝ),
    L mom=w.L → D mom=w.D →
    (WallCover (L Q.child) (fun s=>L Q.child s+D Q.child s) w.a w.b ∧
     Convex ℝ (jointWallInteriorOn w.a w.b (L Q.child) (fun s=>L Q.child s+D Q.child s))) →
    (∀ s∈Icc w.a w.b,0<D Q.child s) → Icc w.a w.b⊆Icc c.start c.finish →
    c.center=(fun s=>base+(ix:ℝ)*ℓ+ℓ/2+vm*w.b+Q.u*(s-w.b)) → c.width=Q.W →
    t 0=w.a → t (Fin.last n)=w.b → Monotone t → (∀ i,t i.castSucc+(T i).val=t i.succ) →
    (∀ i,|(U i).v| * (T i).val≤1 ∧ |(U i).v+(U i).e| * (T i).val≤1 ∧ ∀ r∈Icc (0:ℝ) (T i).val,
      L Q.child (t i.castSucc+r)=(U i).l+(U i).v*r ∧ D Q.child (t i.castSucc+r)=(U i).d+(U i).e*r) →
    cut 0=0 → Monotone cut → (∀ i : Fin z,t (cut i.succ)-t (cut i.castSucc)=h) → w.b-t (cut (Fin.last z))≤h →
    1≤V₀ → m≤V (a+1) → V (a+1)≤parent → 1≤kChild → kChild^3=2*V (a+1) → 192≤pref → Γ₀≤Γ →
    (∀ w' : JointWallPhysicalReceiverWindow φ hφ V (a+1) d α,w'.b-w'.a=h →
      ∀ F : JointWallPhysicalReceiverGrid w',‖F.flow‖≤Real.exp (rate*(w'.b-w'.a))) →
    JointWallChildSlices (φ:=φ) (hφ:=hφ) (fun i=>(U i).S) t
      (jointWallPhysicalAncestor (fun i=>(w.history i).layer)) (L Q.child) (D Q.child) (V (a+1)) α d
      rate (Γ*(2*parent)^(4/3:ℝ)/2) h := by
  obtain ⟨Γ₀,m,gp,hm,go⟩:=joint_wall_physical_child_criterion hk hk₁ D1 budget ha
  refine ⟨Γ₀,m,gp,hm,?_⟩
  intro φ hφ a f n z V₀ V w L D mom base vm ℓ k ix Q c t T der U cut h rate pref Γ kChild parent
    lm dm geom wide time center width st en ord clock charts c0 cm dur rem V1 active low k1 cube pref0 price ih
  obtain ⟨w',wf,wl,wL,wD,old,last,snoc⟩:=joint_wall_appended_receiver_window w L D mom
    base vm ℓ k ix Q c lm dm geom wide time center width
  let G : JointWallPhysicalReceiverGrid w':=
    {n:=n,t:=t,T:=T,der:=der,U:=U,first:=st.trans wf.symm,last:=en.trans wl.symm,ord:=ord,clock:=clock,
     charts:=fun i r hr=>by rw [wL,wD];exact (charts i).2.2 r hr,
     small:=fun i=>⟨(charts i).1,(charts i).2.1⟩}
  have pay:=go V₀ (fun i=>(w.history i).layer) c w' G cut h rate pref Γ kChild parent snoc
    c0 cm dur (by change t (Fin.last n)-_≤h;rw [en];exact rem) V1 active low k1 cube pref0 price ih
  rw [wL,wD] at pay
  exact pay
end KS.Stability