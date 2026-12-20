import KS.Stability.Ritz.ModeLedgerFinset
import KS.Stability.Ritz.ModeLedgerStored
import KS.Stability.Ritz.FiniteMomentOutput
import KS.Stability.Ritz.Sector0Certified
import KS.Stability.Ritz.Sector1Certified

open Metric
namespace KS.Stability.RitzModeLedger
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def scalarBox (odd : Bool) (n k : ℕ) : ShotIntBall :=
  let q := (RitzMomentRows.storedMoment n k).q
  if n=0 then ShotIntBall.whole 0 else
    if odd then (q.v3.re.add q.v3.re).add q.d1.re else q.v1.re

noncomputable def scalarTerm (ε : ℝ) (z ζ : ℂ) (odd : Bool) (n k : ℕ) : ℝ :=
  let V := ritzPotentialModes ε z ζ n k
  let D := ritzSecondModes ε z ζ n k
  let b := ritzRate z n k
  if odd then ((V/b^3)+(V/b^3)+D/b).re else (V/b).re

def totalBox (odd : Bool) (xs : List Entry) : ShotIntBall :=
  (xs.map (fun a => scalarBox odd a.n a.k)).foldr ShotIntBall.add (ShotIntBall.whole 0)

theorem scalar_boxes :
    totalBox false entries = ⟨425000000000000032282226,76326663296438881⟩ ∧
    totalBox true entries = ⟨392937408152969033205418,160779334324051818⟩ := by
  constructor <;> rfl

private theorem sum_holds (xs : List Entry) (odd : Bool) (f : ℕ → ℕ → ℝ)
    (H : ∀ a ∈ xs, (scalarBox odd a.n a.k).Holds (f a.n a.k)) :
    (totalBox odd xs).Holds (xs.map (fun a => f a.n a.k)).sum := by
  induction xs with
  | nil => simpa [totalBox] using ShotIntBall.holds_whole 0
  | cons a xs ih =>
    exact ShotIntBall.holds_add (H a (by simp)) (ih (fun b hb => H b (by simp [hb])))

theorem physical_scalar_error {r ε : ℝ} (e0 : 0 ≤ ε) (eu : ε ≤ 1/10^19)
    (rl : 99/100 ≤ r) (ru : r ≤ 1) (rt : r^3+ε*r=1)
    {u : ℝ × ℝ} (hu : u ∈ closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    (odd : Bool) :
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let c := ∑ n ∈ Finset.range 33, ∑ k : Fin (n+1), scalarTerm ε z (shotArg u) odd n k.val
    let d := ritzNominal (if odd then RitzSector1.affine else RitzSector0.affine)
    |c-d| ≤ (2:ℝ)/10^7 ∧ 0.39 ≤ c := by
  intro z c d
  have H (a : Entry) (ha : a ∈ entries) :
      (scalarBox odd a.n a.k).Holds (scalarTerm ε z (shotArg u) odd a.n a.k) := by
    obtain ⟨hn,hk,_⟩ := from_stored ha
    by_cases zero : a.n = 0
    · have kz : a.k=0 := by omega
      simp [zero,kz,scalarBox,scalarTerm,ritzRate,ShotIntBall.whole,ShotIntBall.Holds]
    · let k : Fin (a.n+1) := ⟨a.k,Nat.lt_succ_of_le hk⟩
      have check := RitzMomentRows.storedMoment_checked a.n hn k
      have data := check.2.2
      simp only [zero,ite_false] at data
      have valid := data.1
      obtain ⟨v1,_,v3,d1⟩ := ShotIntBox.ritz_quotients_hold e0 eu rl ru rt hu hn hk _ valid
      cases odd with
      | false => simpa [scalarBox,scalarTerm,zero] using v1.1
      | true => simpa [scalarBox,scalarTerm,zero] using
          ShotIntBall.holds_add (ShotIntBall.holds_add v3.1 v3.1) d1.1
  have B := sum_holds entries odd _ H
  rw [indexed_finset_sum] at B
  change (totalBox odd entries).Holds c at B
  cases h : odd with
  | false =>
    rw [h,scalar_boxes.1] at B
    simp only [ShotIntBall.Holds] at B
    have I := abs_le.mp B
    dsimp only [d]; rw [h]
    norm_num [ritzNominal,ritzBase,RitzSector0.affine,shotScale] at I ⊢
    constructor; · rw [abs_le]; constructor <;> linarith [I.1,I.2]
    · linarith [I.1]
  | true =>
    rw [h,scalar_boxes.2] at B
    simp only [ShotIntBall.Holds] at B
    have I := abs_le.mp B
    dsimp only [d]; rw [h]
    norm_num [ritzNominal,ritzBase,RitzSector1.affine,shotScale] at I ⊢
    constructor; · rw [abs_le]; constructor <;> linarith [I.1,I.2]
    · linarith [I.1]

end KS.Stability.RitzModeLedger