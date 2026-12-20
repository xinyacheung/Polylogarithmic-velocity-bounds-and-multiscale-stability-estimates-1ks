import KS.Stability.Ritz.GramCache
open Finset
namespace KS.Stability.RitzGram
open ShotIntBox

def fastPair (a c:Col) (j n k m l:ℕ):ℤ :=
  if n=0 ∨ m=0 then 0 else
    let A:=cachedBox a n k
    let C:=cachedBox c m l
    let u:=((A.mul C).mul (cachedLap j (n+m) (k+l))).re
    let v:=((A.mul C.conj).mul (cachedLap j (n+m) (k+(m-l)))).re
    let p:=(u.add v).rationalScale 1 2
    p.mid+p.rad
def fastPart (a c:Col) (j n k:ℕ):ℤ:=sumZ 11 (fun m l=>fastPair a c j n k m l)

theorem fastPart_eq (a c:Col) (j:Fin 4) (n:ℕ) (hn:n<11) (k:Fin (n+1)):
    fastPart a c j.val n k.val=part a c j.val n k.val := by
  dsimp only [fastPart,part]
  rw [sumZ_eq,sumZ_eq];apply sum_congr rfl;intro m hm;apply sum_congr rfl;intro l _
  have ml:m<11:=mem_range.mp hm
  by_cases Z:n=0 ∨ m=0
  · simp [fastPair,lowPair,Z]
  have pos:0<n+m:=by omega
  have up:n+m≤20:=by omega
  have v:cachedLap j.val (n+m) (k.val+l.val)=lapBox (n+m) (k.val+l.val) j.val:=cachedLap_eq j (n+m) pos up ⟨_,by omega⟩
  have w:cachedLap j.val (n+m) (k.val+(m-l.val))=lapBox (n+m) (k.val+(m-l.val)) j.val:=cachedLap_eq j (n+m) pos up ⟨_,by omega⟩
  simp only [fastPair,lowPair,Z,ite_false,pairBox,cachedBox_eq a n hn k,cachedBox_eq c m ml l,v,w]
end KS.Stability.RitzGram
