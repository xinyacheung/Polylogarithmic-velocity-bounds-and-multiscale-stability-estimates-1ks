import KS.Stability.ShockProfiles.ShootingIntegerRows
import KS.Stability.ShockProfiles.ShootingDirection
open Complex Finset
namespace KS.Stability.ShotIntBox
def power (b : ShotIntBox) : ℕ→ShotIntBox
  | 0 => whole 1
  | n+1 => (power b n).mul b
theorem holds_power {b : ShotIntBox} {z : ℂ} (h : b.Holds z) (n : ℕ) :
    (b.power n).Holds (z^n) := by
  induction n with
  | zero => simpa [power] using holds_whole 1
  | succ n ih => exact holds_mul ih h
def monoD (w d : ShotIntBox) (k l : ℕ) :=
  let x := (((whole k).mul (w.power (k-1))).mul d).mul (w.conj.power l)
  let y := (w.power k).mul (((whole l).mul (w.conj.power (l-1))).mul d.conj)
  x.add y
theorem holds_monoD {w d : ShotIntBox} {v η : ℂ} (hw : w.Holds v) (hd : d.Holds η) (k l : ℕ) :
    (monoD w d k l).Holds (shockShotMonomial v η k l) := by
  simpa [monoD,shockShotMonomial] using holds_add
    (holds_mul (holds_mul (holds_mul (holds_whole (k:ℤ)) (holds_power hw (k-1))) hd) (holds_power (holds_conj hw) l))
    (holds_mul (holds_power hw k) (holds_mul (holds_mul (holds_whole (l:ℤ)) (holds_power (holds_conj hw) (l-1))) (holds_conj hd)))
def jet (T : Table) (z w : ShotIntBox) (j n : ℕ) :=
  finSum (n+2) fun k =>
    (((T n k.val).mul (w.power k.val)).mul (w.conj.power (n+1-k.val))).mul
      ((mode z n k.val).neg.power j)
def diffJet (T : Table) (z w d : ShotIntBox) (j n : ℕ) :=
  finSum (n+2) fun k => ((T n k.val).mul ((mode z n k.val).neg.power j)).mul
    (monoD w d k.val (n+1-k.val))
theorem holds_jet {T : Table} {ε : ℝ} {z w : ShotIntBox} {u v : ℂ} {n : ℕ}
    (ht : ∀ k : Fin (n+2),(T n k.val).Holds (shockCoefficients ε u n k))
    (hz : z.Holds u) (hw : w.Holds v) (j : ℕ) :
    (jet T z w j n).Holds (shockSpatialLayer ε u v j n 0) := by
  simp only [shockSpatialLayer,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  apply holds_finSum; intro k
  exact holds_mul (holds_mul (holds_mul (ht k) (holds_power hw _))
    (holds_power (holds_conj hw) _)) (holds_power (holds_neg (holds_mode hz n k)) j)
theorem holds_diffJet {T : Table} {ε : ℝ} {z w d : ShotIntBox} {u v η : ℂ} {n : ℕ}
    (ht : ∀ k : Fin (n+2),(T n k.val).Holds (shockCoefficients ε u n k)) (hz : z.Holds u)
    (hw : w.Holds v) (hd : d.Holds η) (j : ℕ) :
    (diffJet T z w d j n).Holds (shockShotDerivative ε u v η j n) := by
  apply holds_finSum; intro k
  exact holds_mul (holds_mul (ht k) (holds_power (holds_neg (holds_mode hz n k)) j))
    (holds_monoD hw hd _ _)
end KS.Stability.ShotIntBox