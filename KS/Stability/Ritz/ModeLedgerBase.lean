import KS.Stability.Ritz.ReadoutModes
import KS.Stability.Ritz.ModeSlots

namespace KS.Stability.RitzModeLedger

structure Entry where
  n : ℕ
  k : ℕ
  osc : ShotIntBox
  x : ShotIntBox
  y : ShotIntBox
  z : ShotIntBox
  w : ShotIntBox

def row (n : ℕ) (o x y z w : ℕ → ShotIntBox) : List Entry :=
  (List.range (n+1)).map fun k => ⟨n,k,o k,x k,y k,z k,w k⟩

def center (b : ShotIntBox) : RitzPhase := ⟨b.re.mid,b.im.mid⟩

def toMode (a : Entry) : RitzReadoutMode :=
  ⟨center a.osc,center a.x,center a.y,center a.z,center a.w⟩

def upper (b : ShotIntBox) : ℤ := |b.re.mid| + b.re.rad + |b.im.mid| + b.im.rad

def radius (b : ShotIntBox) : ℤ := b.re.rad + b.im.rad

def keep (a : Entry) : Bool :=
  decide (shotScale / 10^12 ≤ max (max (upper a.x) (upper a.y)) (max (upper a.z) (upper a.w)))

def channel (a : Entry) (j : Fin 4) : ShotIntBox :=
  match j with
  | 0 => a.x
  | 1 => a.y
  | 2 => a.z
  | 3 => a.w

def charge (a : Entry) (j : Fin 4) : ℤ :=
  let c := channel a j
  if keep a then radius c +
    (upper c * 4096 * (2 * radius a.osc + 2) + shotScale - 1) / shotScale + 1
  else upper c

def bill (as : List Entry) (j : Fin 4) : ℤ := (as.map fun a => charge a j).sum

end KS.Stability.RitzModeLedger