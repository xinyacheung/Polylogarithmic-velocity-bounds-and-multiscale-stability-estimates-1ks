import KS.Stability.DeepWings.ActualSparseAdjacent
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
open Set
namespace KS.Stability

/-- An ordered packet containing at least one stride of original labels
meets the fixed coarse lattice. This applies also to a packet whose
labels are spread over many distinct, individually light fibers. -/
theorem actual_deep_wing_stride_hits_packet {m : ℕ} (hm : 0<m)
    (J : Finset ℤ)
    (convex : ∀ i∈J,∀ j∈J,∀ k : ℤ,i≤k → k≤j → k∈J)
    (size : m≤J.card) :
    ∃ k∈J,k % (m:ℤ)=0 := by
  have hn := Finset.card_pos.mp (hm.trans_le size)
  let l := J.min' hn
  let r := J.max' hn
  have lo : l∈J := Finset.min'_mem J hn
  have hi : r∈J := Finset.max'_mem J hn
  have cover : J⊆Finset.Icc l r := fun k h =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le J k h,Finset.le_max' J k h⟩
  have lr : l≤r := (Finset.mem_Icc.mp (cover lo)).2
  have width : (m:ℤ)≤r+1-l := by
    have H : (m:ℤ)≤((Finset.Icc l r).card:ℤ) := by
      exact_mod_cast size.trans (Finset.card_le_card cover)
    have E : (((Finset.Icc l r).card):ℤ)=r+1-l := Int.card_Icc_of_le l r (by omega)
    exact H.trans_eq E
  have mp : (0:ℤ)<m := by exact_mod_cast hm
  have zero : (0:ℤ)∈(Finset.Ico l (l+(m:ℤ))).image (· % (m:ℤ)) := by
    rw [Int.image_Ico_emod l (m:ℤ) mp.le]
    exact Finset.mem_Ico.mpr ⟨le_rfl,mp⟩
  obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp zero
  have kk := Finset.mem_Ico.mp hk
  have kr : k≤r := by omega
  have hit := convex l lo r hi k kk.1 kr
  exact ⟨k,hit,eq⟩

/-- A large stable fiber on the left and a whole packet on its right
produce a fixed sparse consecutive edge. The right edge can be paid
even when every individual right-hand fiber is below maturity. -/
theorem actual_deep_wing_stride_packet_adjacent {a b : ℤ} {m : ℕ} (hm : 0<m)
    (Z : ℤ→ℝ) (mon : MonotoneOn Z (↑(Finset.Icc a b) : Set ℤ))
    {x W : ℝ} (mature : m≤((Finset.Icc a b).filter (fun k=>Z k=x)).card)
    (packet : m≤((Finset.Icc a b).filter (fun k=>x<Z k ∧ Z k<x+W)).card) :
    let R := (Finset.Icc a b).filter (fun k=>k%(m:ℤ)=0)
    ∃ k∈R,Z k=x ∧ 0<Z (deepWingSuccessor R k)-Z k ∧ Z (deepWingSuccessor R k)-Z k<W := by
  intro R
  let D := Finset.Icc a b
  let E := D.filter (fun k=>Z k=x)
  let F := D.filter (fun k=>x<Z k ∧ Z k<x+W)
  have interval (i j k : ℤ) (hi : i∈D) (hj : j∈D) (ik : i≤k) (kj : k≤j) : k∈D :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1.trans ik,kj.trans (Finset.mem_Icc.mp hj).2⟩
  obtain ⟨i,hi,mi⟩ := actual_deep_wing_stride_hits_packet hm E
    (fun i hi j hj k ik kj => by
      obtain ⟨iD,ei⟩ := Finset.mem_filter.mp hi
      obtain ⟨jD,ej⟩ := Finset.mem_filter.mp hj
      have kD := interval i j k iD jD ik kj
      have l := mon iD kD ik
      have r := mon kD jD kj
      exact Finset.mem_filter.mpr ⟨kD,le_antisymm (r.trans_eq ej) (ei.symm.trans_le l)⟩) mature
  obtain ⟨j,hj,mj⟩ := actual_deep_wing_stride_hits_packet hm F
    (fun i hi j hj k ik kj => by
      obtain ⟨iD,ei⟩ := Finset.mem_filter.mp hi
      obtain ⟨jD,ej⟩ := Finset.mem_filter.mp hj
      have kD := interval i j k iD jD ik kj
      exact Finset.mem_filter.mpr ⟨kD,ei.1.trans_le (mon iD kD ik),(mon kD jD kj).trans_lt ej.2⟩) packet
  obtain ⟨iD,ex⟩ := Finset.mem_filter.mp hi
  obtain ⟨jD,ey⟩ := Finset.mem_filter.mp hj
  have iR : i∈R := Finset.mem_filter.mpr ⟨iD,mi⟩
  have jR : j∈R := Finset.mem_filter.mpr ⟨jD,mj⟩
  obtain ⟨k,hk,eq,pos,bound⟩ := actual_deep_wing_sparse_adjacent R Z
    (fun a ha b hb le => mon (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 le)
    iR jR (by simpa only [ex] using ey.1)
  exact ⟨k,hk,eq.trans ex,sub_pos.mpr pos,lt_of_le_of_lt bound (by linarith only [ex,ey.2])⟩

end KS.Stability
