import KS.Stability.Estimates.SignedMacroProtectedMother
import KS.Stability.Estimates.SignedMacroClippedWindow
import KS.Stability.JointWalls.ReceiverGridAgreement
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 2000000 in
/-- Reduce the operator of any given physical grid to the operators of
actual clipped windows within a fixed drift distance. The meshes and
their agreement with the caller's original evolution are constructed. -/
theorem signed_macro_receiver_localization {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (hα : 0<α) (hs : 2*κ<α) (hE : 0<4/3-α-2*κ) :
    ∃ Γ₀ m₀ K : ℝ,0≤Γ₀ ∧ 1<m₀ ∧ 0≤K ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (N : ℕ) (w : JointWallPhysicalReceiverWindow φ hφ (scaleAmplitude V₀ (κ/2000)) N d α)
    (G : JointWallPhysicalReceiverGrid w) (_base ℓ k W P Γ gain : ℝ),
    let V:=scaleAmplitude V₀ (κ/2000) N
    let vm:=(w.history (Fin.last N)).layer.speed
    1≤V₀ → m₀≤V → 1≤k → k^3=2*V → Γ₀≤Γ → 192≤P → 0≤gain → 0<ℓ →
    1≤W → 4*ℓ≤W → 1032*k^4*(w.b-w.a)≤k*W → 8*Γ*k^4*(w.b-w.a)≤k*W →
    Γ*k^4*(w.b-w.a)+gain+Real.log 2≤k*ℓ →
    (∀ (c : JointWallPhysicalReceiverWindow φ hφ (scaleAmplitude V₀ (κ/2000)) N d α),
      c.history=w.history → c.a=w.a → c.b=w.b → ∀ o : ℝ,
      (∀ s x,x∈Icc (c.L s) (c.L s+c.D s) → x∈Icc (w.L s) (w.L s+w.D s) ∧ |x-(o+vm*s)|≤3*W) →
      ∀ H : JointWallPhysicalReceiverGrid c,‖H.flow‖≤Real.exp (-gain)) →
    ‖G.flow‖≤9*(Real.exp (-gain)+144*P*K*Real.exp (-(k*W)/16)) := by
  obtain ⟨γ,m₀,K,γp,m₁,Kp,step⟩:=signed_macro_protected_mother hk hk₁ D1 budget hα hs hE
  refine ⟨γ,m₀,K,γp,m₁,Kp,?_⟩
  intro φ hφ V₀ N w G base ℓ k W P Γ gain V vm V₁ active k₁ cube price pref gain₀ ell floor cells age sep gap localRate
  have v1 : 1≤V:=m₁.le.trans active
  have wp:=zero_lt_one.trans_le floor
  let grid:=fun s=>motherGridIndices (w.L s) (w.D s) (base+vm*s) ℓ
  obtain ⟨m,I,Z,_,_,anchors,lookup⟩:=joint_wall_active_receiver_index (w.L w.a) (w.D w.a) (base+vm*w.a)
    (w.L w.b) (w.D w.b) (base+vm*w.b) ℓ (w.wide _ ⟨w.ordered,le_rfl⟩) ell
  let o:=fun j=>base+(I j:ℝ)*ℓ+ℓ/2
  let L : Fin (m+1)→ℝ→ℝ:=Fin.cases w.L (fun j s=>max (w.L s) (o j-3*W+vm*s))
  let R : Fin (m+1)→ℝ→ℝ:=Fin.cases (fun s=>w.L s+w.D s) (fun j s=>min (w.L s+w.D s) (o j+3*W+vm*s))
  let D:=fun j s=>R j s-L j s
  have d0 : D 0=w.D:=by funext s;change w.L s+w.D s-w.L s=w.D s;ring
  have l0 : L 0=w.L:=rfl
  have mesh:=joint_wall_active_marked_mesh φ hφ w.L w.D w.a w.b base vm ℓ W (fun _=>vm) Z I
    G.t G.ord G.first G.last 1 zero_lt_one w.start w.ordered ell wp cells w.cover w.hull w.wide
    (fun _=>by simp;linarith) (fun j=>(anchors j).2.2.1) (fun j=>(anchors j).2.1) (fun j=>(anchors j).1)
  simp only [sub_self,zero_mul,add_zero] at mesh
  obtain ⟨wide,_,der,n,t,T,cut,U,st,en,ord,c0,cm,cs,clock,chart⟩:=mesh
  have charts (j i r) (rr : r∈Icc (0:ℝ) (T i).val) : L j (t i.castSucc+r)=(U j i).l+(U j i).v*r ∧
      D j (t i.castSucc+r)=(U j i).d+(U j i).e*r := (chart j i).2.2 r rr
  have pos (j s) (ht : s∈Icc w.a w.b) : 0<D j s:=sub_pos.mpr (wide j s ht)
  let H : JointWallPhysicalReceiverGrid w :=
    {n:=n,t:=t,T:=T,der:=der,U:=U 0,first:=st,last:=en,ord:=ord,clock:=clock,
     charts:=fun i r rr=>by simpa only [l0,d0] using charts 0 i r rr,
     small:=fun i=>⟨(chart 0 i).1,(chart 0 i).2.1⟩}
  have eqn:=joint_wall_receiver_grid_agreement G H cut c0 cm cs
  have run:=step t T der U L D 0 V₀ N w.history base ℓ k W P Γ gain
  dsimp only at run
  rw [st,en,l0,d0] at run
  rw [eqn]
  change ‖jointWallConjugatedFlow _ _ (wallForwardNodes _ (Fin.last n))‖≤_
  apply run V₁ active k₁ cube price pref gain₀ ell ord w.start clock charts pos
    (fun i=>⟨(chart 0 i).1,(chart 0 i).2.1⟩) w.time (by simpa only [l0,d0] using w.space) gap
  intro i hi z hz close
  obtain ⟨j,ij,_⟩:=lookup i (by simpa only [l0,d0] using hi) z (by simpa only [l0,d0] using hz) close
  subst i
  obtain ⟨c,ch,ca,cb,edges,inside⟩:=signed_macro_clipped_window w base vm ℓ W (I j) (Z j) ell cells
    (anchors j).2.2.1 (anchors j).1 (anchors j).2.1
  have left (s) : c.L s=L j.succ s:=(edges s).1
  have right (s) : c.L s+c.D s=R j.succ s:=(edges s).2
  have width (s) : c.D s=D j.succ s:=by dsimp only [D];rw [←right,←left];ring
  let J : JointWallPhysicalReceiverGrid c :=
    {n:=n,t:=t,T:=T,der:=der,U:=U j.succ,first:=st.trans ca.symm,last:=en.trans cb.symm,ord:=ord,clock:=clock,
     charts:=fun i r rr=>by rw [left,width];exact charts _ _ _ rr,
     small:=fun i=>⟨(chart _ i).1,(chart _ i).2.1⟩}
  have cl (s) : L j.succ s=max (w.L s) (o j+vm*s-3*W) ∧
      L j.succ s+D j.succ s=min (w.L s+w.D s) (o j+vm*s+3*W) := by
    rw [←left,←width,(edges s).2,(edges s).1]
    constructor <;> congr 1 <;> ring
  have speed (s) (ht : s∈Icc w.a w.b) (x : ℝ) (hx : x∈Icc (w.L s) (w.L s+w.D s)) :
      |physicalKSHeightSlope φ hφ s x-vm|≤k^3 := by
    rw [cube]
    have a:=(w.history (Fin.last N)).true_velocity v1 (w.time _ ht) (w.space _ s ht x hx)
    change |physicalKSHeightSlope φ hφ s x-vm|≤V at a
    exact a.trans (by linarith only [v1])
  have point (c' s) (ht : s∈Icc w.a w.b) (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      L c' s+D c' s*y∈Icc (L c' s) (L c' s+D c' s) :=
    ⟨le_add_of_nonneg_right (mul_nonneg (pos _ _ ht).le hy.1),
     add_le_add (le_refl _) (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 (pos _ _ ht).le)⟩
  let Q : StoppedGridPair φ hφ L D 0 w.a w.b base vm ℓ k (I j) :=
    {child:=j.succ,u:=vm,W:=W,floor:=floor,cells:=cells,move:=by simp;linarith,age:=age,
     clip:=fun s _=>by simpa only [sub_self,zero_mul,add_zero,l0,d0,o] using cl s,
     speed:=fun s ht y hy=>⟨speed s ht _ (inside s _ (by rw [left,width];exact point _ _ ht y hy)).1,
       speed s ht _ (by simpa only [l0,d0] using point 0 s ht y hy)⟩}
  refine ⟨Q,le_rfl,by simpa only [Q,vm,sub_self,abs_zero] using zero_le_one.trans v1,sep,?_⟩
  have cost:=localRate c ch ca cb (o j) inside J
  simpa only [JointWallPhysicalReceiverGrid.flow,J,ch,ca,cb,left,width,Q] using cost
end KS.Stability


