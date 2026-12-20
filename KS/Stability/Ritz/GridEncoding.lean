import KS.Stability.Ritz.ThreeChannels
namespace KS.Stability
structure RitzCell where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ
  b : ℤ
  deriving Inhabited, DecidableEq, Repr
def ritzBase : ℤ:=2^192
def ritzDen : ℤ:=25*2^400
def ritzUnit : ℤ:=25*2^16
def ritzInputU (c : ℤ) (i : ℕ) (h : RitzCell) : Fin 3→ℤ :=
  ![c*(128*h.x+i*h.y)*(25*2^9),-c*h.y*ritzUnit,-h.b*(25*2^208)]
def ritzInputV (i : ℕ) (h : RitzCell) : Fin 3→ℤ :=
  ![ritzDen,(2*(i:ℤ)+1)*(25*2^392),h.b*(25*2^208)]
def ritzInputD (c : ℤ) (h : RitzCell) : ℤ :=
  c*(47*h.w+50*h.z)*2^15-h.b^2*ritzUnit
noncomputable def ritzNominal (x : ℤ) : ℝ := (x:ℝ)/ritzBase
set_option exponentiation.threshold 512 in
theorem ritz_grid_encoding (c : ℤ) (i : ℕ) (h : RitzCell) :
    let a:=ritzNominal
    let D:ℝ:=ritzDen
    let g:ℝ:=(i:ℝ)/128
    (fun k : Fin 3=>((ritzInputU c i h k:ℤ):ℝ)/D)=
      ![a c*(a h.x+g*a h.y),-(a c*a h.y),-a h.b] ∧
    (fun k : Fin 3=>((ritzInputV i h k:ℤ):ℝ)/D)=![1,g+1/256,a h.b] ∧
    (ritzInputD c h:ℝ)/D=a c*((47/50)*a h.w+a h.z)-(a h.b)^2 := by
  intro a D g
  constructor
  · funext k;fin_cases k <;> norm_num [ritzInputU,ritzDen,ritzUnit,ritzNominal,ritzBase,a,D,g] <;> ring
  constructor
  · funext k;fin_cases k <;> norm_num [ritzInputV,ritzDen,ritzNominal,ritzBase,a,D,g] <;> ring
  · norm_num [ritzInputD,ritzDen,ritzUnit,ritzNominal,ritzBase,a,D]; ring

end KS.Stability
