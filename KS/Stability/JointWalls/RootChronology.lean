import KS.Stability.JointWalls.RootRefinement
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- On any prescribed positive horizon after a single entrance, choose
all complete root windows with their exact duration and a unique final
remainder. The whole canonical mesh can then be refined by each local tree. -/
theorem joint_wall_root_chronology (H : ℝ≥0) (e h : ℝ)
    (ep : 0≤e) (eh : e≤H.val) (hp : 0<h) :
    ∃ (q : ℕ) (j : Fin (q+3) → TimeInterval H) (T : Fin (q+2) → ℝ≥0),
      j 0=initialTime H ∧ j (Fin.last (q+2))=terminalTime H ∧
      (∀ i,(j i.castSucc).val+(T i).val=(j i.succ).val) ∧
      (∀ i : Fin (q+1),(j i.castSucc.succ).val=e+(i.val:ℝ)*h) ∧
      (∀ i : Fin q,(T i.castSucc.succ).val=h) ∧
      (T (Fin.last (q+1))).val<h := by
  let q:=⌊(H.val-e)/h⌋₊
  have pos : 0≤(H.val-e)/h := div_nonneg (sub_nonneg.mpr eh) hp.le
  have lower : (q:ℝ)*h≤H.val-e := (le_div_iff₀ hp).mp (Nat.floor_le pos)
  have upper : H.val-e<((q:ℝ)+1)*h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  let core (i : Fin (q+1)) : TimeInterval H := ⟨e+(i.val:ℝ)*h,
    add_nonneg ep (mul_nonneg (by positivity) hp.le),by
      have idx : i.val≤q := Nat.le_of_lt_succ i.isLt
      have step := mul_le_mul_of_nonneg_right (show (i.val:ℝ)≤q by exact_mod_cast idx) hp.le
      exact (le_sub_iff_add_le'.mp (step.trans lower))⟩
  let suffix : Fin (q+2) → TimeInterval H := Fin.lastCases (terminalTime H) core
  let j : Fin (q+3) → TimeInterval H := Fin.cases (initialTime H) suffix
  have middle (i : Fin (q+1)) : j i.castSucc.succ=core i := by simp [j,suffix]
  have ends : j (Fin.last (q+2))=terminalTime H := by change suffix (Fin.last (q+1))=_;simp [suffix]
  have start : j 0=initialTime H := rfl
  have order (i : Fin (q+2)) : (j i.castSucc).val≤(j i.succ).val := by
    refine Fin.cases ?_ (fun u=>?_) i
    · change 0≤(j (0:Fin (q+2)).succ).val
      exact (j _).property.1
    · refine Fin.lastCases ?_ (fun z=>?_) u
      · change (j (Fin.last q).succ.castSucc).val≤(j (Fin.last (q+2))).val
        rw [ends];exact (j _).property.2
      · change (j z.castSucc.castSucc.succ).val≤(j z.succ.castSucc.succ).val
        rw [middle,middle]
        change e+(z.val:ℝ)*h≤e+((z.val+1:ℕ):ℝ)*h
        push_cast
        linarith only [hp]
  let T (i : Fin (q+2)) : ℝ≥0 := ⟨(j i.succ).val-(j i.castSucc).val,sub_nonneg.mpr (order i)⟩
  refine ⟨q,j,T,start,ends,fun i=>by dsimp only [T];ring,fun i=>congrArg Subtype.val (middle i),?_,?_⟩
  · intro i
    change (j i.succ.castSucc.succ).val-(j i.castSucc.castSucc.succ).val=h
    rw [middle,middle]
    change e+((i.val+1:ℕ):ℝ)*h-(e+(i.val:ℝ)*h)=h
    push_cast
    ring
  · change (j (Fin.last (q+2))).val-(j (Fin.last q).castSucc.succ).val<h
    rw [ends,middle]
    change H.val-(e+(q:ℝ)*h)<h
    nlinarith only [upper]
end KS.Stability