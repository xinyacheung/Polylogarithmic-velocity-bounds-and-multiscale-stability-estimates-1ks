import KS.Stability.Ritz.IntegerPhase
import KS.Stability.Ritz.GridEncoding
namespace KS.Stability
structure RitzReadoutMode where
  rate : RitzPhase
  x : RitzPhase
  y : RitzPhase
  z : RitzPhase
  w : RitzPhase
  deriving DecidableEq, Inhabited
structure RitzReadoutSum where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ
  deriving DecidableEq, Inhabited
namespace RitzReadoutMode
def rounded (c p : RitzPhase) : ℤ := (c.x*p.x-c.y*p.y)/shotScale
def next (m : RitzReadoutMode) (p : RitzPhase) : RitzPhase :=
  ⟨rounded m.rate p,(m.rate.x*p.y+m.rate.y*p.x)/shotScale⟩
def update (m : RitzReadoutMode) (p : RitzPhase) (a : RitzReadoutSum) : RitzReadoutSum :=
  ⟨a.x+rounded m.x p,a.y+rounded m.y p,a.z+rounded m.z p,a.w+rounded m.w p⟩
def cell : List RitzReadoutMode→List RitzPhase→Option (List RitzPhase × RitzReadoutSum)
  | [],[] => some ([],⟨0,0,0,0⟩)
  | m::ms,p::ps => do
    if 4*shotScale^2<p.x^2+p.y^2 then none else
      let (qs,a)←cell ms ps
      some (m.next p::qs,m.update p a)
  | _,_ => none
def close (v w den : ℤ) := decide ((abs (v-w))*10^11≤den)
def price (i : ℕ) (sqrt : ℤ) (a : RitzReadoutSum) (h g : RitzCell) : Bool :=
  let P:=shotScale
  let B:=ritzBase
  let D:=P*B
  h.x==g.x && h.y==g.y && h.z==g.z && h.w==g.w &&
    close (a.x*B) (h.x*P) D && close (a.y*B) (h.y*P) D && close (a.z*B) (h.z*P) D &&
    close (a.w*125*B) ((125*h.w+B)*P) (125*D) &&
    close (a.y*sqrt*B) (h.b*P^2) (P*D) &&
    close ((128*a.x+i*a.y)*sqrt*B) (g.b*128*P^2) (128*P*D)
def scan (modes : List RitzReadoutMode) (sqrt : ℤ) : ℕ→List RitzCell→List RitzCell→List RitzPhase→Option (List RitzPhase)
  | _,[],[],ps => some ps
  | i,h::hs,g::gs,ps => do
    let (qs,a)←cell modes ps
    if price i sqrt a h g then scan modes sqrt (i+1) hs gs qs else none
  | _,_,_,_ => none
end RitzReadoutMode
end KS.Stability
