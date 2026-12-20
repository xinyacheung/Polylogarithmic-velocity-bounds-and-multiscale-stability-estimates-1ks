import KS.Stability.Ritz.ModeSlots
open Complex Metric
namespace KS.Stability.ShotIntBox
theorem ritzMode_holds {r ε : ℝ} (e0 : 0≤ε) (eu : ε≤1/10^19) (rl : 99/100≤r) (ru : r≤1) (rt : r^3+ε*r=1)
    (n k : ℕ) :
    let z : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    (ritzMode n k).Holds (ritzRate z n k) := by
  intro z;have hz:=(ShotIntegerCertificate.parameters e0 eu rl ru rt).2
  simpa only [ritzMode,ritzRate,Int.cast_natCast] using holds_add (holds_mul (holds_whole (k:ℤ)) hz)
    (holds_mul (holds_whole ((n-k:ℕ):ℤ)) (holds_conj hz))
theorem ritzTruncated_holds {r ε : ℝ} (e0 : 0≤ε) (eu : ε≤1/10^19) (rl : 99/100≤r) (ru : r≤1) (rt : r^3+ε*r=1)
    {u : ℝ×ℝ} (hu : u∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    {n k : ℕ} (hn : n≤32) (hk : k≤n) :
    let z : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    (truncatedV n k).Holds (ritzPotentialModes ε z (shotArg u) n k) ∧
    (truncatedD n k).Holds (ritzSecondModes ε z (shotArg u) n k) := by
  intro z
  let b:=ritzRate z n k
  let f:=fun p=>ritzBinPower (ritzSeriesEntry ε z (shotArg u)) p n k
  have B:=ritzMode_holds e0 eu rl ru rt n k
  have B2:=holds_mul B B
  have H (p : ℕ) (hp : p≤5) := RitzCauchyData.actual_power_boxes e0 eu rl ru rt hu p hp n hn k hk
  have E:=(ShotIntegerCertificate.parameters e0 eu rl ru rt).1
  have Z4:=holds_mul (H 4 (by decide)) B2
  have D:=scale_holds Z4 3 10 (by decide)
  have V:=holds_add (holds_add (holds_add (scale_holds (holds_mul Z4 B2) (-3) 40 (by decide))
      (scale_holds (holds_mul (H 1 (by decide)) B) 1 2 (by decide)))
      (scale_holds (holds_mul (H 5 (by decide)) B) (-3) 40 (by decide)))
      (scale_holds (holds_mul Z4 E) (-3) 40 (by decide))
  have ve : ritzPotentialModes ε z (shotArg u) n k=
      (-3:ℂ)*(f 4*(b*b)*(b*b))/40+1*(f 1*b)/2+(-3)*(f 5*b)/40+(-3)*(f 4*(b*b)*(ε:ℂ))/40:=by
    simp only [ritzPotentialModes,ritzJetCoeffs,f,b];ring
  have de : ritzSecondModes ε z (shotArg u) n k=(3:ℂ)*(f 4*(b*b))/10:=by
    simp only [ritzSecondModes,ritzJetCoeffs,f,b];ring
  rw [ve,de]
  exact ⟨by simpa only [Int.cast_neg,Int.cast_ofNat,Int.cast_one,truncatedV,RitzCauchyData.powers,f,b,z] using V,
    by simpa only [Int.cast_ofNat,truncatedD,RitzCauchyData.powers,f,b,z] using D⟩
end KS.Stability.ShotIntBox
