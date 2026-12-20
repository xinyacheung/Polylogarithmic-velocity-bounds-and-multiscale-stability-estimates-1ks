import KS.Stability.JointWalls.RootChronology
import KS.Stability.JointWalls.RootWindowPrice
import KS.Stability.JointWalls.AdjacentSlice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 1500000 in
/-- Price a real long root with no temporal mesh or remainder hypothesis.
Each complete-window input is the norm of a single true canonical window;
the uniform root chronology and both partial-window estimates are built here. -/
theorem joint_wall_regular_root_price (A σ d α κ ct r J : ℝ)
    (hA : 0≤A) (hd : 0≤d) (hα : 0≤α) (hκ : 0≤κ) (hct : 0<ct) (hr : 0≤r) (hJ : 0≤J) :
    ∃ B Γ : ℝ,0≤B ∧ 0≤Γ ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (a : ℝ) (H : ℝ≥0) (R final M e : ℝ) (layer : PhysicalFiniteHeightLayer φ hφ),
    let h:=ct*M^(d-κ)
    let weight:=fun s=>ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1=>layer) s) (-3*R) (6*R)
    0<a → 0<R → H.val≤final → 1≤M → M≤A*(1+Real.log (2+final))^σ →
    0≤e → e≤H.val → e≤J*M^(d+2) → layer.θ=M^(-(2/3+α)) → layer.age≤M^d → (layer.L:ℝ)≤M →
    (∀ s∈Icc a (a+H.val),∀ x∈Icc (-3*R) (-3*R+6*R),|physicalKSHeightSlope φ hφ s x|≤M) →
    (∀ (s : ℝ) (T : ℝ≥0) (der : ℝ) (U : CanonicalWallCell φ hφ s T der),
      a+e≤s → s+T.val≤a+H.val → T.val=h → U.l= -3*R → U.d=6*R → U.v=0 → U.e=0 →
      ‖jointWallConjugatedFlow (weight s) (weight (s+T.val)) U.S‖≤Real.exp (r*T.val)) →
    JointWallRootGridPrice φ hφ a H R (Real.exp (B+Γ*final)) := by
  obtain ⟨B,Γ,hB,hΓ,price⟩ := joint_wall_root_window_price A σ d α κ ct r (129/2) J hA hd hα hκ hct.le hr le_rfl hJ
  refine ⟨B,Γ,hB,hΓ,?_⟩
  intro φ hφ a H R final M e layer h weight ha hR ht hM poly ep eh fee θ age cap slope full
  have hp : 0<h := mul_pos hct (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _)
  obtain ⟨q,j,T,start,last,clock,mid,lens,rem⟩ := joint_wall_root_chronology H e h ep eh hp
  obtain ⟨D,U,static⟩ := joint_wall_root_static_cells (φ:=φ) (hφ:=hφ) ha (-3*R) (6*R) (by linarith only [hR]) j T clock
  let enter : Fin (q+2+1):=⟨1,by omega⟩
  let cut (i : Fin (q+1)) : Fin (q+2-enter.val+1):=⟨i.val,by dsimp only [enter];omega⟩
  have within (i : Fin (q+3)) : a+(j i).val∈Icc a (a+H.val) :=
    ⟨le_add_of_nonneg_right (j i).property.1,add_le_add (le_refl a) (j i).property.2⟩
  have first : (j 0).val=0 := by rw [start];rfl
  have entry : (j enter).val=e := by
    rw [show enter=(0:Fin (q+1)).castSucc.succ by apply Fin.ext;simp [enter]]
    simpa only [Fin.val_zero,Nat.cast_zero,zero_mul,add_zero] using mid 0
  have endt : (j (Fin.last (q+2))).val=H.val := by rw [last];rfl
  have Hprice := price a H R final M 0 j T D U enter layer cut
  dsimp only at Hprice
  apply Hprice ha hR start last clock static ht hM poly (Fin.ext rfl) (fun i k ik=>show i.val≤k.val from ik)
  · intro s hs x hx
    simpa only [sub_zero] using slope s ⟨(within _).1.trans hs.1,hs.2.trans (within _).2⟩ x hx
  · rw [entry,first];linarith only [fee]
  · exact θ
  · exact age
  · exact cap
  · let i:=Fin.last (q+1)
    have t:=clock i
    have eqidx : (⟨enter.val+(cut (Fin.last q)).val,by dsimp only [enter,cut];omega⟩ : Fin (q+3))=i.castSucc :=
      Fin.ext (by change 1+q=q+1;omega)
    rw [eqidx]
    change a+(j i.succ).val-(a+(j i.castSucc).val)≤h
    linarith only [t,rem.le]
  · intro i
    let idx : Fin (q+2):=i.castSucc.succ
    let p : Fin (q+2-enter.val):=⟨i.val,by dsimp only [enter];omega⟩
    have stidx : (⟨enter.val+(cut i.castSucc).val,by dsimp only [enter,cut];omega⟩ : Fin (q+3))=idx.castSucc := Fin.ext (by change 1+i.val=i.val+1;omega)
    have enidx : (⟨enter.val+(cut i.succ).val,by dsimp only [enter,cut];omega⟩ : Fin (q+3))=idx.succ := Fin.ext (by change 1+(i.val+1)=(i.val+1)+1;omega)
    have zidx : (⟨enter.val+p.val,by dsimp only [enter,p];omega⟩ : Fin (q+2))=idx := Fin.ext (by change 1+i.val=i.val+1;omega)
    have stCut : cut i.castSucc=p.castSucc := Fin.ext rfl
    have enCut : cut i.succ=p.succ := Fin.ext rfl
    rw [stidx,enidx,stCut,enCut,joint_wall_adjacent_slice,zidx]
    have same := mid i.castSucc
    have low : a+e≤a+(j idx.castSucc).val := by
      change a+e≤a+(j i.castSucc.castSucc.succ).val
      rw [same]
      linarith only [mul_nonneg (show 0≤(i.castSucc.val:ℝ) by positivity) hp.le]
    have t:=clock idx
    have fin := (within idx.succ).2
    have Hfull := full (a+(j idx.castSucc).val) (T idx) D (U idx) low (by linarith only [t,fin]) (lens i)
      (static idx).1 (static idx).2.1 (static idx).2.2.1 (static idx).2.2.2
    rw [show a+(j idx.castSucc).val+(T idx).val=a+(j idx.succ).val by linarith only [t]] at Hfull
    rw [show a+(j idx.succ).val-(a+(j idx.castSucc).val)=(T idx).val by linarith only [t]]
    exact Hfull
  · intro s hs x hx
    simpa only [sub_zero] using slope s ⟨(within _).1.trans hs.1,hs.2.trans (within _).2⟩ x hx
end KS.Stability