import KS.Stability.SeparatedScales.ForwardPhaseSlots
open Complex Finset
namespace KS.Stability.ForwardPhase
open ShotIntBox RitzGram
abbrev Mode := ℕ × ℕ
def modes : List Mode := (List.range 6).flatMap (fun n=>(List.range (n+2)).map (fun k=>(n+1,k)))
def plusIdx (i j:Mode):Mode := (i.1+j.1,i.2+j.2)
def valid (d:ℕ) (i:Mode):Prop := 0 < i.1 ∧ i.1 ≤ d ∧ i.2 ≤ i.1
theorem mode_valid {i:Mode} (h:i∈modes):valid 6 i:=by
  obtain ⟨n,hn,rest⟩:=List.mem_flatMap.mp h
  obtain ⟨k,hk,e⟩:=List.mem_map.mp rest
  subst i;have nlow:=List.mem_range.mp hn;have klow:=List.mem_range.mp hk
  unfold valid;dsimp;omega
theorem plus_valid {i j:Mode} {d e:ℕ} (a:valid d i) (b:valid e j):valid (d+e) (plusIdx i j):=by
  rcases a with ⟨al,au,ak⟩; rcases b with ⟨bl,bu,bk⟩
  exact ⟨Nat.add_pos_left al _,Nat.add_le_add au bu,Nat.add_le_add ak bk⟩

section
variable {R : Type} [Add R] [Mul R] [Zero R]
def total (l:List Mode) (f:Mode→R):R:=(l.map f).foldr (·+·) 0
def lin (y t:Mode→R) (m:Mode→ℕ→R) (i u:Mode) (h:ℕ):R :=
  y i*m (plusIdx i u) (h+1)+t i*m (plusIdx i u) h
def pair (y t:Mode→R) (m:Mode→ℕ→R) (i j:Mode):R :=
  y j*lin y t m i j 1+t j*lin y t m i j 0
def mixed (y t:Mode→R) (m:Mode→ℕ→R) (L:Mode→ℕ→R) (j k:Mode):R :=
  let v:=plusIdx j k
  let m0:=y j*L v 1+t j*L v 0
  let m1:=y j*L v 0
  m0*(t k*m v 0+y k*m v 1)+m1*(t k*m v 1+y k*m v 2)
end

noncomputable def yy (ζ:ℂ) (i:Mode):ℂ:=Y ζ i.1 i.2
noncomputable def tt (ζ:ℂ) (i:Mode):ℂ:=T ζ i.1 i.2
noncomputable def mm (i:Mode) (j:ℕ):ℂ:=(j.factorial:ℂ)/ritzRate z i.1 i.2^(j+1)
noncomputable def LL (ζ:ℂ) (u:Mode) (h:ℕ):ℂ:=total modes (fun i=>lin (yy ζ) (tt ζ) mm i u h)
noncomputable def c6 (ζ:ℂ):ℂ:=total modes (tt ζ)
noncomputable def row6 (ζ:ℂ):ℂ:=total modes (fun i=>total modes (pair (yy ζ) (tt ζ) mm i))
noncomputable def kernel6 (ζ:ℂ):ℂ:=2*total modes (fun i=>total modes (fun j=>pair (yy ζ) (tt ζ) mm i j*mm (plusIdx i j) 0))
noncomputable def inner6 (ζ:ℂ):ℂ:=2*total modes (fun j=>total modes (mixed (yy ζ) (tt ζ) mm (LL ζ) j))

scoped instance : Add ShotIntBox := ⟨ShotIntBox.add⟩
scoped instance : Mul ShotIntBox := ⟨ShotIntBox.mul⟩
scoped instance : Zero ShotIntBox := ⟨whole 0⟩
def yb (i:Mode):ShotIntBox:=yBox i.1 i.2
def tb (i:Mode):ShotIntBox:=tBox i.1 i.2
def mb (i:Mode) (j:ℕ):ShotIntBox:=cachedLap j i.1 i.2
def lb (i:Mode) (j:ℕ):ShotIntBox:=total modes (fun a=>lin yb tb mb a i j)

theorem total_holds (l:List Mode) (p:Mode→ShotIntBox) (f:Mode→ℂ)
    (H:∀ i∈l,(p i).Holds (f i)):(total l p).Holds (total l f):=by
  induction l with
  | nil=>change (whole 0).Holds (0:ℂ);simpa only [Int.cast_zero] using holds_whole 0
  | cons i l ih=>
    exact holds_add (H i (by simp)) (ih (fun u hu=>H u (List.mem_cons_of_mem _ hu)))

theorem moment_holds {i:Mode} (v:valid 20 i) {j:ℕ} (hj:j<4): (mb i j).Holds (mm i j):=by
  obtain ⟨lo,up,ki⟩:=v
  rw [mb,cachedLap_eq ⟨j,hj⟩ i.1 lo up ⟨i.2,by omega⟩]
  have H:=lapBox_holds (r:=1) (ε:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    i.1 i.2 j (low_denom ⟨i.1,Nat.lt_succ_of_le up⟩ lo ⟨i.2,Nat.lt_succ_of_le ki⟩)
  simpa only [mm,z,show 3*(1:ℝ)^2+4*0=3 by norm_num] using H

end KS.Stability.ForwardPhase