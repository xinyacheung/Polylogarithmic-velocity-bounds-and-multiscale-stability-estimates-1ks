import KS.Stability.Ritz.IntegerCell
import KS.Stability.Ritz.FinitePotential
import KS.Stability.Ritz.ExpandedTruePowers
open Complex
namespace KS.Stability
structure RitzMomentQuotients where
  v1 : ShotIntBox
  v2 : ShotIntBox
  v3 : ShotIntBox
  d1 : ShotIntBox
  deriving DecidableEq
namespace ShotIntBox
def ritzMode (n k : ℕ) := ((whole k).mul ShotIntegerCertificate.z).add ((whole ((n-k:ℕ):ℤ)).mul ShotIntegerCertificate.z.conj)
def truncatedD (n k : ℕ) :=
  let b:=ritzMode n k
  scale ((RitzCauchyData.P4 n k).mul (b.mul b)) 3 10
def truncatedV (n k : ℕ) :=
  let b:=ritzMode n k
  let b2:=b.mul b
  let p:=RitzCauchyData.P4 n k
  let e:=ShotIntegerCertificate.e
  (((scale ((p.mul b2).mul b2) (-3) 40).add (scale ((RitzCauchyData.P1 n k).mul b) 1 2)).add
    (scale ((RitzCauchyData.P5 n k).mul b) (-3) 40)).add (scale ((p.mul b2).mul e) (-3) 40)
def validMoments (n k : ℕ) (q : RitzMomentQuotients) :=
  let b:=ritzMode n k
  residualOK (truncatedV n k) b q.v1 && residualOK q.v1 b q.v2 &&
    residualOK q.v2 b q.v3 && residualOK (truncatedD n k) b q.d1
def ritzCellMoment (n k j : ℕ) := scale (moment25 (scale (ritzMode n k) (-1) 128) j) 1 (128^(j+1))
def ritzOsc (n k : ℕ) := exp25 (scale (ritzMode n k) (-1) 128)
def ritzW (n k : ℕ) :=
  let half:=exp25 (scale (ritzMode n k) (-1) 256)
  ((whole (if n=0 then 1 else 0)).add (scale (RitzCauchyData.P4 n k) (-3) 20)).mul half
def ritzX (q : RitzMomentQuotients) (n k : ℕ) :=
  (((scale q.v3 2 1).add q.d1).mul (ritzCellMoment n k 0)).add (q.v2.mul (ritzCellMoment n k 1))
def ritzY (q : RitzMomentQuotients) (n k : ℕ) := q.v2.mul (ritzCellMoment n k 0)
def ritzZ (q : RitzMomentQuotients) (n k : ℕ) :=
  (scale (((scale q.v3 2 1).add q.d1).mul (ritzCellMoment n k 1)) 256 1).add (scale (q.v2.mul (ritzCellMoment n k 2)) 128 1)
end ShotIntBox
end KS.Stability
