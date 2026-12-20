import KS.Stability.JointWalls.RootStoppingPrice
import KS.Stability.JointWalls.RootSuffixExit
import KS.Stability.JointWalls.RootPrefixEntrance
import KS.Stability.JointWalls.RootSliceRough
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 1600000 in
/-- Uniform price from the real unweighted entrance and precisely the
conjugated complete and final incomplete windows of its complementary
suffix. All three are operators on the original static-box grid. -/
theorem joint_wall_root_window_price (A σ d α κ ct r rough J : ℝ)
    (hA : 0≤A) (hd : 0≤d) (hα : 0≤α) (hκ : 0≤κ) (hct : 0≤ct) (hr : 0≤r) (hq : (129/2:ℝ)≤rough) (hJ : 0≤J) :
    ∃ B Γ : ℝ,0≤B ∧ 0≤Γ ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (a : ℝ) (H : ℝ≥0) (R final M u : ℝ) {n z : ℕ} (j : Fin (n+1) → TimeInterval H) (T : Fin n → ℝ≥0)
    (Mder : ℝ) (U : (i : Fin n) → CanonicalWallCell φ hφ (a+(j i.castSucc).val) (T i) Mder)
    (enter : Fin (n+1)) (layer : PhysicalFiniteHeightLayer φ hφ) (cut : Fin (z+1) → Fin (n-enter.val+1)),
    let S := fun i=>(U i).S
    let t := fun i=>a+(j i).val
    let k := n-enter.val
    let node := fun i : Fin (k+1)=>(⟨enter.val+i.val,by dsimp only [k] at i;omega⟩ : Fin (n+1))
    let P := fun i : Fin k=>S ⟨enter.val+i.val,by dsimp only [k] at i;omega⟩
    let clock := fun i=>t (node i)
    let e := cut (Fin.last z)
    let W := fun i=>ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1 => layer) (clock i)) (-3*R) (6*R)
    0<a → 0<R → j 0=initialTime H → j (Fin.last n)=terminalTime H → (∀ i,(j i.castSucc).val+(T i).val=(j i.succ).val) →
    (∀ i,(U i).l= -3*R ∧ (U i).d=6*R ∧ (U i).v=0 ∧ (U i).e=0) → H.val≤final → 1≤M →
    M≤A*(1+Real.log (2+final))^σ → cut 0=0 → Monotone cut →
    (∀ s∈Icc (t 0) (t enter),∀ x∈Icc (-3*R) (-3*R+6*R),|physicalKSHeightSlope φ hφ s x-u|≤M) →
    t enter-t 0≤J*M^(d+2) → layer.θ=M^(-(2/3+α)) → layer.age≤M^d → (layer.L:ℝ)≤M →
    t (Fin.last n)-clock e≤ct*M^(d-κ) →
    (∀ i : Fin z,let p:=cut i.castSucc;let q:=cut i.succ
      ‖jointWallConjugatedFlow (W p) (W q) (jointWallSlice P p q)‖≤Real.exp (r*(clock q-clock p))) →
    (∀ s∈Icc (clock e) (t (Fin.last n)),∀ x∈Icc (-3*R) (-3*R+6*R),|physicalKSHeightSlope φ hφ s x-u|≤M) →
    JointWallRootGridPrice φ hφ a H R (Real.exp (B+Γ*final)) := by
  let c := 129/2*J
  have hc : 0≤c := mul_nonneg (by norm_num) hJ
  obtain ⟨B,Γ,hB,hΓ,est⟩ := joint_wall_root_stopping_price A σ d α κ ct r rough c (d+10/3)
    hA hd hα hκ hct hr (by linarith only [hq]) hc (by linarith)
  refine ⟨B,Γ,hB,hΓ,?_⟩
  intro φ hφ a H R final M u n z j T Mder U enter layer cut S t k node P clock e W ha hR start last dt static len hM poly first cord amp duration theta age lcap rem full tail
  have mpos := zero_lt_one.trans_le hM
  have absdt (i : Fin n) : t i.castSucc+(T i).val=t i.succ := by dsimp only [t];rw [add_assoc,dt]
  have ord : Monotone t := Fin.monotone_iff_le_succ.mpr (fun i=>(le_add_of_nonneg_right (T i).property).trans (absdt i).le)
  have st : t 0=a := by dsimp only [t];rw [start];exact add_zero a
  have en : t (Fin.last n)=a+H.val := by dsimp only [t];rw [last];rfl
  have early := joint_wall_root_prefix_entrance t T U (-3*R) (6*R) u M d J enter (mul_pos (by norm_num) hR) (st.symm ▸ ha) ord absdt static hM hJ amp duration
  let ix := fun i : Fin k=>(⟨enter.val+i.val,by dsimp only [k] at i;omega⟩ : Fin n)
  let T' := fun i=>T (ix i)
  let V := fun i=>U (ix i)
  have tailClock (i : Fin k) : clock i.castSucc+(T' i).val=clock i.succ := by
    have same : node i.succ=(ix i).succ := Fin.ext (by change enter.val+(i.val+1)=enter.val+i.val+1;omega)
    change t (ix i).castSucc+(T (ix i)).val=t (node i.succ)
    rw [same,absdt]
  have ord' : Monotone clock := Fin.monotone_iff_le_succ.mpr (fun i=>(le_add_of_nonneg_right (T' i).property).trans (tailClock i).le)
  have last' : clock (Fin.last k)=t (Fin.last n) := by
    apply congrArg t
    apply Fin.ext
    change enter.val+(n-enter.val)=n
    omega
  have pos' : 0<clock e := (st.symm ▸ ha : 0<t 0).trans_le (ord (Fin.zero_le (node e)))
  have F := joint_wall_root_slice_rough clock T' V (-3*R) (6*R) u M e (Fin.last k) (Fin.le_last _)
    (mul_pos (by norm_num) hR) pos' ord' tailClock (fun i=>static (ix i)) hM (by simpa only [last'] using tail)
  rw [last'] at F
  have after : clock e≤t (Fin.last n) := ord (Fin.le_last (node e))
  have raw : ‖jointWallSlice P e (Fin.last k)‖≤Real.exp (rough*M^(4/3:ℝ)*(t (Fin.last n)-clock e)) :=
    F.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg mpos.le _)) (sub_nonneg.mpr after)))
  have deep := joint_wall_root_suffix_exit layer S t ord enter cut first cord (fun _=>-3*R) (fun _=>6*R)
    M α d r (rough*M^(4/3:ℝ)) (ct*M^(d-κ)) mpos theta age lcap hr (mul_nonneg (by linarith only [hq]) (Real.rpow_nonneg mpos.le _)) rem full raw
  have elapsed : t (Fin.last n)-t enter≤final := by
    have low := ord (Fin.zero_le enter)
    linarith only [low,st,en,len]
  apply est a H R final M (t (Fin.last n)-t enter) j T Mder U enter start last dt static (H.property.trans len) hM elapsed poly deep
  apply early.trans
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc)
end KS.Stability