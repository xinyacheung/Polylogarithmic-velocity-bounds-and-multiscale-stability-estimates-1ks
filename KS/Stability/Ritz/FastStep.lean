import KS.Stability.Ritz.Block
open Finset
namespace KS.Stability.RitzState
def fastStep (s : RitzState) (c : ℤ) (i : ℕ) (h : RitzCell) : Option RitzState :=
  let v₀:=ritzDen
  let v₁:=(2*(i:ℤ)+1)*(25*2^392)
  let v₂:=h.b*(25*2^208)
  let t₀:=s.a*v₀+s.b*v₁+s.c*v₂
  let t₁:=s.b*v₀+s.d*v₁+s.e*v₂
  let t₂:=s.c*v₀+s.e*v₁+s.f*v₂
  let p:=ritzInputD c h*ritzDen^2-(v₀*t₀+v₁*t₁+v₂*t₂)
  if p≤0 then none else
    let r₀:=(c*(128*h.x+i*h.y)*(25*2^9))*ritzDen-t₀
    let r₁:=(-c*h.y*ritzUnit)*ritzDen-t₁
    let r₂:=(-h.b*(25*2^208))*ritzDen-t₂
    some ⟨s.a+r₀*r₀/p+3,s.b+r₀*r₁/p,s.c+r₀*r₂/p,s.d+r₁*r₁/p+3,s.e+r₁*r₂/p,s.f+r₂*r₂/p+3⟩
-- Evaluate the factor 2^392 in the integer update below.
set_option exponentiation.threshold 400 in
theorem step_fast (s : RitzState) (c : ℤ) (i : ℕ) (h : RitzCell) : s.step c i h=s.fastStep c i h := by
  let v:=ritzInputV i h
  let t₀:=s.a*v 0+s.b*v 1+s.c*v 2
  let t₁:=s.b*v 0+s.d*v 1+s.e*v 2
  let t₂:=s.c*v 0+s.e*v 1+s.f*v 2
  have P : ritzIPivot ritzDen (ritzInputD c h) s.mat v=
      ritzInputD c h*ritzDen^2-(v 0*t₀+v 1*t₁+v 2*t₂) := by
    simp [ritzIPivot,mat,t₀,t₁,t₂,Fin.sum_univ_three];ring
  have R (k : Fin 3) : ritzIRes ritzDen s.mat (ritzInputU c i h) v k=
      ritzInputU c i h k*ritzDen-(![t₀,t₁,t₂] k) := by
    fin_cases k <;> simp [ritzIRes,mat,t₀,t₁,t₂,Fin.sum_univ_three]
  change (if 0<ritzIPivot _ _ _ v then _ else _)=_
  rw [P];unfold fastStep
  dsimp only
  change _=(if ritzInputD c h*ritzDen^2-(v 0*t₀+v 1*t₁+v 2*t₂)≤0 then none else _)
  by_cases pos : 0<ritzInputD c h*ritzDen^2-(v 0*t₀+v 1*t₁+v 2*t₂)
  · rw [ite_eq_left pos,ite_eq_right (not_le.mpr pos)]
    simp [ofMat,ritzIUpdate,ritzIRes,Fin.sum_univ_three,v,t₀,t₁,t₂,mat,ritzInputV,ritzInputU]
  · rw [ite_eq_right pos,ite_eq_left (le_of_not_gt pos)]
def quickScan (c : ℤ) (i : ℕ) (rows : List RitzCell) (tail : RitzState) : Option RitzState :=
  match rows with
  | [] => some tail
  | h::hs => do
      let s←quickScan c (i+1) hs tail
      s.fastStep c i h
theorem scan_quick (c : ℤ) (i : ℕ) (rows : List RitzCell) (tail : RitzState) :
    scan c i rows tail=quickScan c i rows tail := by
  induction rows generalizing i with
  | nil => rfl
  | cons h hs ih => simp only [scan,quickScan,ih,step_fast]

end KS.Stability.RitzState
