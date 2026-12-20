import KS.Stability.DeepWings.ActualStridePacket
import Mathlib.Data.Finset.Prod
open Set
namespace KS.Stability

/-- Charging the unit lattice boxes immediately to the right of each
fixed coarse representative loses at most one stride at the right boundary. -/
theorem actual_deep_wing_stride_card {a b : ℤ} {m : ℕ} (hm : 0<m) (ab : a≤b) :
    let I := Finset.Icc a b
    let R := I.filter (fun k=>k%(m:ℤ)=0)
    R.card*m≤I.card+(m-1) := by
  intro I R
  let B := R ×ˢ Finset.range m
  let place : ℤ × ℕ → ℤ := fun q => q.1+(q.2:ℤ)
  have mp : (0:ℤ)<m := by exact_mod_cast hm
  have move (q : ℤ × ℕ) (hq : q∈B) : place q % (m:ℤ)=(q.2:ℤ) := by
    obtain ⟨office,small⟩ := Finset.mem_product.mp hq
    have d := (Finset.mem_filter.mp office).2
    have lt : (q.2:ℤ)<m := by exact_mod_cast Finset.mem_range.mp small
    have rem := Int.emod_eq_of_lt (Int.natCast_nonneg q.2) lt
    dsimp only [place]
    rw [Int.add_emod,d,zero_add,Int.emod_emod,rem]
  have inject : Set.InjOn place ↑B := by
    intro q hq p hp eq
    have val := congrArg (fun z : ℤ=>z%(m:ℤ)) eq
    rw [move q hq,move p hp] at val
    have sec : q.2=p.2 := by exact_mod_cast val
    have first : q.1=p.1 := by dsimp only [place] at eq; omega
    exact Prod.ext first sec
  have embedding : B.image place⊆Finset.Icc a (b+(m:ℤ)-1) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hk,hr⟩ := Finset.mem_product.mp hq
    have pos := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    have small : (q.2:ℤ)<m := by exact_mod_cast Finset.mem_range.mp hr
    have nonneg : 0≤(q.2:ℤ) := by positivity
    apply Finset.mem_Icc.mpr
    dsimp only [place]
    omega
  have cb := Finset.card_le_card embedding
  rw [Finset.card_image_of_injOn inject,Finset.card_product,Finset.card_range] at cb
  have old : (I.card:ℤ)=b+1-a := Int.card_Icc_of_le a b (by omega)
  have new : (((Finset.Icc a (b+(m:ℤ)-1)).card):ℤ)=b+(m:ℤ)-a := by
    calc
      _ = (b+(m:ℤ)-1)+1-a := Int.card_Icc_of_le a (b+(m:ℤ)-1) (by omega)
      _ = _ := by omega
  change R.card*m≤_ at cb
  have hcast : ((R.card*m:ℕ):ℤ)≤((Finset.Icc a (b+(m:ℤ)-1)).card:ℤ) := by
    exact_mod_cast cb
  have sub : ((m-1:ℕ):ℤ)=(m:ℤ)-1 := Int.ofNat_sub (by omega)
  have result : ((R.card*m:ℕ):ℤ)≤((I.card+(m-1):ℕ):ℤ) := by
    rw [new] at hcast
    rw [Int.natCast_add,old,sub]
    omega
  exact_mod_cast result

end KS.Stability
