import KS.Stability.JointWalls.PhysicalReceiverWindow
import KS.Stability.JointWalls.StrictLargeRoot
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The receiving-window statement applies to the actual clamped large
root, with one column, one time cell, the prescribed width and the same
operator and endpoint weights. -/
theorem joint_wall_large_root_from_receiver_grid (R : ℝ≥0) (m g d α κ ct rate : ℝ)
    (price : ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ),‖h1D1 φ‖≤(R:ℝ) →
      ∀ V₀,m≤V₀ → ∀ w : JointWallPhysicalReceiverWindow φ hφ (scaleAmplitude V₀ g) 0 d α,
      w.b-w.a=ct*V₀^(d-κ) → ∀ G : JointWallPhysicalReceiverGrid w,‖G.flow‖≤Real.exp (rate*(w.b-w.a))) :
    JointWallLargeRootRate R m d α κ ct rate := by
  intro φ hφ hR V₀ high p slow center wp s T der U beginTime endTime len hl hd hv he W
  let A:=scaleAmplitude V₀ g
  have asgn (i : Fin 1) : ∃ c : HLProtectedReceiver φ hφ (A i.val) d α,
      c.layer=p.layer ∧ c.start=p.start ∧ c.finish=p.finish ∧ c.center=p.center ∧ c.width=p.width:=by
    have eqn : A i.val=V₀:=by rw [show i.val=0 by omega];exact scaleAmplitude_zero .. 
    rw [eqn];exact ⟨p,rfl,rfl,rfl,rfl,rfl⟩
  choose h prop using asgn
  have order:=le_add_of_nonneg_right (a:=s) T.property
  have hs : s∈Icc p.start p.finish:=⟨beginTime,order.trans endTime⟩
  have inside : |(0:ℝ)-p.center s|≤3*p.width:=by rw [center];simp only [sub_zero,abs_zero];linarith
  have warm:=(p.room s hs 0 inside).1
  have start : 0<s:=by nlinarith only [warm,p.layer.hAge,sq_nonneg ((V₀^(-(1/3:ℝ)))^2)]
  let L:=fun _ : ℝ=> -3*p.width
  let D:=fun _ : ℝ=>6*p.width
  have left (t : ℝ) : L t= -3*p.width+0*t:=by simp [L]
  have right (t : ℝ) : L t+D t=3*p.width+0*t:=by dsimp only [L,D];ring
  let w : JointWallPhysicalReceiverWindow φ hφ A 0 d α:=
    {history:=h,a:=s,b:=s+T.val,L:=L,D:=D,start:=start,ordered:=order,
     cover:=.leaf order _ 0 _ 0 (fun t _=>left t) (fun t _=>right t),
     hull:=joint_wall_local_affine_interior _ _ _ _ _ 0 _ 0 (fun t _=>⟨left t,right t⟩),
     wide:=fun _ _=>mul_pos (by norm_num) wp,
     time:=fun i=>by rw [(prop i).2.1,(prop i).2.2.1];exact Icc_subset_Icc beginTime endTime,
     space:=by
       intro i t ht x hx
       rw [(prop i).2.2.2.1,(prop i).2.2.2.2,center,sub_zero]
       obtain ⟨lo,hi⟩:=hx
       dsimp only [L,D] at lo hi
       exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩}
  let clock : Fin 2 → ℝ:=Fin.cases s (fun _ : Fin 1=>s+T.val)
  have init (i : Fin 1) : clock i.castSucc=s:=by fin_cases i;rfl
  have put (i : Fin 1) : ∃ Z : CanonicalWallCell φ hφ (clock i.castSucc) T der,
      Z.l=U.l ∧ Z.d=U.d ∧ Z.v=U.v ∧ Z.e=U.e ∧ Z.S=U.S:=by
    rw [init];exact ⟨U,rfl,rfl,rfl,rfl,rfl⟩
  choose Z cz using put
  let G : JointWallPhysicalReceiverGrid w:=
    {n:=1,t:=clock,T:=fun _=>T,der:=der,U:=Z,first:=rfl,last:=rfl,
     ord:=Fin.monotone_iff_le_succ.mpr (fun i=>by fin_cases i;exact order),
     clock:=fun i=>by fin_cases i;rfl,
     charts:=by
       intro i r rr
       change -3*p.width=(Z i).l+(Z i).v*r ∧ 6*p.width=(Z i).d+(Z i).e*r
       simp only [(cz i).1,(cz i).2.1,(cz i).2.2.1,(cz i).2.2.2.1,hl,hd,hv,he,zero_mul,add_zero,and_self],
     small:=by
       intro i
       simp only [(cz i).2.2.1,(cz i).2.2.2.1,hv,he,zero_add,abs_zero,zero_mul,zero_le_one,and_self]}
  have paid:=price φ hφ hR V₀ high w (by change s+T.val-s=_;rwa [add_sub_cancel_left]) G
  have agg : (fun i=>(h i).layer)=(fun _ : Fin 1=>p.layer):=funext (fun i=>(prop i).1)
  have op : wallForwardNodes (fun i=>(Z i).S) (Fin.last 1)=U.S:=by
    apply ContinuousLinearMap.ext
    intro x
    change (Z 0).S x=U.S x
    rw [(cz 0).2.2.2.2]
  change ‖jointWallConjugatedFlow _ _ (wallForwardNodes (fun i=>(Z i).S) (Fin.last 1))‖≤Real.exp (rate*(s+T.val-s)) at paid
  dsimp only [JointWallPhysicalReceiverGrid.flow,G,w] at paid
  rw [agg,op,add_sub_cancel_left] at paid
  exact paid
end KS.Stability