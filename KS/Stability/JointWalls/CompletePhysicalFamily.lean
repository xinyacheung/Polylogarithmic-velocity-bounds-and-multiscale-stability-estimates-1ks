import KS.Stability.JointWalls.CompleteReceiverClock
import KS.Stability.JointWalls.ReceiverGridAgreement
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 1200000 in
/-- Generate a complete real family at a given mother. Its refined parent
operator equals the one to be priced and its lowering cuts already point
into each actual child trajectory. -/
theorem joint_wall_complete_physical_family {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (Γ : ℝ) (hg : 0≤Γ) :
    ∃ ct cx cut₀ : ℝ,0<ct ∧ 0<cx ∧ 1≤cut₀ ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {A : ℕ → ℝ} {a : ℕ} (w : JointWallPhysicalReceiverWindow φ hφ A a d α)
    (G : JointWallPhysicalReceiverGrid w) (base h : ℝ),
    let V:=A a
    let p:=w.history (Fin.last a)
    let T:=w.b-w.a
    let W:=cx*p.layer.age*V^(1-κ)
    let ℓ:=W/4
    let k:=(2*V)^(1/3:ℝ)
    let vm:=p.layer.speed
    let grid:=fun s=>motherGridIndices (w.L s) (w.D s) (base+vm*s) ℓ
    let P:=fun i : ℤ=>base+(i:ℝ)*ℓ+ℓ/2+vm*w.b
    cut₀≤V → T=ct*V^(d-κ) → 0<h →
    ∃ (m n z : ℕ) (I : Fin m → ℤ) (u : Fin m → ℝ) (L D : Fin (m+1) → ℝ → ℝ)
      (t : Fin (n+1) → ℝ) (span : Fin n → ℝ≥0) (cut : Fin (z+1) → Fin (n+1)) (der : ℝ)
      (U : (c : Fin (m+1)) → (i : Fin n) → CanonicalWallCell φ hφ (t i.castSucc) (span i) der),
      let B:=fun s=>ancestorPhysical (jointWallPhysicalAncestor (fun i=>(w.history i).layer) s) (w.L s) (w.D s)
      G.flow=jointWallConjugatedFlow (B w.a) (B w.b) (wallForwardNodes (fun i=>(U 0 i).S) (Fin.last n)) ∧
      L 0=w.L ∧ D 0=w.D ∧ t 0=w.a ∧ t (Fin.last n)=w.b ∧ Monotone t ∧
      cut 0=0 ∧ Monotone cut ∧ (∀ i : Fin z,t (cut i.succ)-t (cut i.castSucc)=h) ∧ w.b-t (cut (Fin.last z))<h ∧
      (∀ i,t i.castSucc+(span i).val=t i.succ) ∧ (∀ c s,s∈Icc w.a w.b → 0<D c s) ∧
      (∀ c,WallCover (L c) (fun s=>L c s+D c s) w.a w.b ∧ Convex ℝ (jointWallInteriorOn w.a w.b (L c) (fun s=>L c s+D c s))) ∧
      (∀ c i,|(U c i).v| * (span i).val≤1 ∧ |(U c i).v+(U c i).e| * (span i).val≤1 ∧
        ∀ r∈Icc (0:ℝ) (span i).val,L c (t i.castSucc+r)=(U c i).l+(U c i).v*r ∧ D c (t i.castSucc+r)=(U c i).d+(U c i).e*r) ∧
      1≤k ∧ k^3=2*V ∧ Γ*k^4*T+Real.log 2≤k*ℓ ∧ 8*Γ*k^4*T≤k*W ∧
      (∀ c,|u c-vm|≤V ∧ JointWallChosenChild p w.b (P (I c)) T W κ (u c) ∧
        ∃ Q : StoppedGridPair φ hφ L D 0 w.a w.b base vm ℓ k (I c),Q.child=c.succ ∧ Q.u=u c ∧ Q.W=W) ∧
      ∀ i∈grid w.b,∀ j∈grid w.a,(i-j).natAbs≤1 → ∃! c,I c=i := by
  obtain ⟨ct,cx,cut₀,tp,xp,tiny,ratio,cut1,gen⟩:=joint_wall_true_mother_family (α:=α) hk hk₁ D1 budget Γ hg
  refine ⟨ct,cx,cut₀,tp,xp,cut1,?_⟩
  intro φ hφ A a w G base h V p T W ℓ k vm grid P high elapsed hp
  have vp:=zero_lt_one.trans_le (cut1.trans high)
  have length : ct*p.layer.age*V^(-κ)=T:=by
    rw [p.age,elapsed,sub_eq_add_neg,Real.rpow_add vp]
    change ct*V^d*V^(-κ)=ct*(V^d*V^(-κ));ring
  have first : w.b-T=w.a:=by dsimp only [T];ring
  obtain ⟨q,z,coarse,old,next,order,st,en,o0,oo,os,n0,no,ns,rem⟩:=joint_wall_complete_receiver_clock G h hp
  have run:=gen V high p w.b base w.L w.D
  dsimp only at run
  rw [length,first] at run
  obtain ⟨m,I,u,L,D,n,t,span,cut,der,U,inj,l0,d0,t0,t1,ord,c0,co,cs,clock,wide,hull,chart,k1,cube,far,near,branches,lookup⟩:=
    run w.start (w.time _) w.cover w.hull w.wide (w.space _) coarse order st en
  let H : JointWallPhysicalReceiverGrid w:=
    {n:=n,t:=t,T:=span,der:=der,U:=U 0,first:=t0,last:=t1,ord:=ord,clock:=clock,
     charts:=fun i r rr=>by simpa only [l0,d0] using (chart 0 i).2.2 r rr,
     small:=fun i=>⟨(chart 0 i).1,(chart 0 i).2.1⟩}
  have eqn:=joint_wall_receiver_grid_agreement G H (fun i=>cut (old i)) (by rw [o0,c0]) (co.comp oo)
    (fun i=>(cs _).trans (os i))
  refine ⟨m,n,q,I,u,L,D,t,span,(fun i=>cut (next i)),der,U,eqn,l0,d0,t0,t1,ord,(congrArg cut n0).trans c0,
    co.comp no,?_,?_,clock,wide,hull,chart,k1,cube,far,near,branches,lookup⟩
  · intro i;change t (cut (next i.succ))-t (cut (next i.castSucc))=h;rw [cs,cs];exact ns i
  · change w.b-t (cut (next (Fin.last q)))<h;rw [cs];exact rem
end KS.Stability