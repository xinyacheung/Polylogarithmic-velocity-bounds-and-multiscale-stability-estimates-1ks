import KS.Stability.JointWalls.RootPrefixEntrance
import KS.Stability.JointWalls.PhysicalChildSlices
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The true unweighted price on any contiguous grid slice depends on its
own elapsed time and slope cap. This applies to the single remainder after
the last complete root window, including an empty remainder. -/
theorem joint_wall_root_slice_rough {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {derivCap : ℝ} {n : ℕ}
    (t : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0)
    (U : (i : Fin n) → CanonicalWallCell φ hφ (t i.castSucc) (T i) derivCap)
    (l D u M : ℝ) (p q : Fin (n+1)) (hpq : p≤q) (hD : 0<D) (ha : 0<t p) (ord : Monotone t)
    (dt : ∀ i,t i.castSucc+(T i).val=t i.succ)
    (static : ∀ i,(U i).l=l ∧ (U i).d=D ∧ (U i).v=0 ∧ (U i).e=0)
    (hM : 1≤M) (amp : ∀ s∈Icc (t p) (t q),∀ x∈Icc l (l+D),|physicalKSHeightSlope φ hφ s x-u|≤M) :
    ‖jointWallSlice (fun i=>(U i).S) p q‖≤Real.exp (129/2*M^(4/3:ℝ)*(t q-t p)) := by
  let k := q.val-p.val
  let node := fun i : Fin (k+1)=>(⟨p.val+i.val,by dsimp only [k] at i;omega⟩ : Fin (n+1))
  let ix := fun i : Fin k=>(⟨p.val+i.val,by dsimp only [k] at i;omega⟩ : Fin n)
  let clock := fun i=>t (node i)
  let J := t q-t p
  let T' := fun i=>T (ix i)
  let V := fun i=>U (ix i)
  have st : clock 0=t p := congrArg t (Fin.ext (Nat.add_zero _))
  have en : clock (Fin.last k)=t q := by
    apply congrArg t
    apply Fin.ext
    change p.val+(q.val-p.val)=q.val
    have := Fin.le_def.mp hpq
    omega
  have monot : Monotone clock := ord.comp (fun i j h=>by change p.val+i.val≤p.val+j.val;exact Nat.add_le_add_left h _)
  have hJ : 0≤J := sub_nonneg.mpr (ord hpq)
  have tc (i : Fin k) : clock i.castSucc+(T' i).val=clock i.succ := by
    have same : node i.succ=(ix i).succ := Fin.ext (by change p.val+(i.val+1)=p.val+i.val+1;omega)
    change t (ix i).castSucc+(T (ix i)).val=t (node i.succ)
    rw [same,dt]
  have pay := joint_wall_root_prefix_entrance clock T' V l D u M (-2) J (Fin.last k) hD (st.symm ▸ ha) monot tc
    (fun i=>static (ix i)) hM hJ (by simpa only [st,en] using amp)
    (by simpa only [st,en,neg_add_cancel,Real.rpow_zero,mul_one] using le_refl J)
  change ‖jointWallSlice (fun i=>(U i).S) p q‖≤Real.exp (129/2*J*M^((-2:ℝ)+10/3)) at pay
  rw [show (-2:ℝ)+10/3=4/3 by norm_num] at pay
  simpa only [J,mul_right_comm (129/2:ℝ)] using pay
end KS.Stability