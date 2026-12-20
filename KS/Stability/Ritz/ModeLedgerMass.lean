import KS.Stability.Ritz.ModeLedgerStored
import KS.Stability.Ritz.ModeLedgerFinset
import KS.Stability.Ritz.FiniteMomentOutput

open Metric
namespace KS.Stability.RitzModeLedger
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def quotientMass (odd : Bool) (n k : ℕ) : ℤ :=
  let q := (RitzMomentRows.storedMoment n k).q
  if n=0 then 0 else
    if odd then 2*q.v3.upper+q.d1.upper else q.v2.upper

theorem mass_integers :
    (entries.map (fun a => quotientMass false a.n a.k)).sum = 4325718766734195452211141 ∧
    (entries.map (fun a => quotientMass true a.n a.k)).sum = 11649904578711814679654835 := by
  constructor <;> rfl

theorem physical_quotient_mass {r ε : ℝ} (e0 : 0 ≤ ε) (eu : ε ≤ 1/10^19)
    (rl : 99/100 ≤ r) (ru : r ≤ 1) (rt : r^3+ε*r=1)
    {u : ℝ × ℝ} (hu : u ∈ closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    (odd : Bool) :
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    (∑ n ∈ Finset.range 33, ∑ k : Fin (n+1),
      let b := ritzRate z n k.val
      let V := ritzPotentialModes ε z (shotArg u) n k.val
      let D := ritzSecondModes ε z (shotArg u) n k.val
      if odd then 2*‖V/b^3‖+‖D/b‖ else ‖V/b^2‖) ≤ if odd then (12:ℝ) else 5 := by
  intro z
  let F := fun (n k : ℕ) =>
    let b := ritzRate z n k
    let V := ritzPotentialModes ε z (shotArg u) n k
    let D := ritzSecondModes ε z (shotArg u) n k
    if odd then 2*‖V/b^3‖+‖D/b‖ else ‖V/b^2‖
  have P : (0:ℝ)<shotScale := by exact_mod_cast shot_scale_pos
  have H (n : ℕ) (hn : n<33) (k : Fin (n+1)) :
      F n k.val ≤ (quotientMass odd n k.val:ℝ)/shotScale := by
    by_cases zero : n=0
    · have kz : k.val=0 := by omega
      simp [zero,kz,quotientMass,F,ritzRate]
    · have check := (RitzMomentRows.storedMoment_checked n (by omega) k).2.2
      simp only [zero,ite_false] at check
      obtain ⟨_,v2,v3,d1⟩ := ShotIntBox.ritz_quotients_hold e0 eu rl ru rt hu (by omega : n≤32)
        (Nat.le_of_lt_succ k.isLt) _ check.1
      have A := (ShotIntBox.norm_bounds v2).2
      have B := (ShotIntBox.norm_bounds v3).2
      have C := (ShotIntBox.norm_bounds d1).2
      apply (le_div_iff₀ P).mpr
      cases odd <;> simp only [quotientMass,F,zero,ite_false,Bool.false_eq_true,ite_true,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
      · nlinarith only [A]
      · nlinarith only [B,C]
  have major : (∑ n ∈ Finset.range 33, ∑ k : Fin (n+1), F n k.val) ≤
      ∑ n ∈ Finset.range 33, ∑ k : Fin (n+1), (quotientMass odd n k.val:ℝ)/shotScale :=
    Finset.sum_le_sum (fun n hn => Finset.sum_le_sum (fun k _ => H n (Finset.mem_range.mp hn) k))
  apply major.trans
  simp only [←Finset.sum_div]
  have E := indexed_finset_sum (quotientMass odd)
  simp only [←Int.cast_sum]
  rw [←E]
  cases odd <;> norm_num [mass_integers.1,mass_integers.2,shotScale]

end KS.Stability.RitzModeLedger