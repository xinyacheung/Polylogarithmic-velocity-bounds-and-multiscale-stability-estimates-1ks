import KS.Stability.ShockProfiles.ShootingBoxRows
import KS.Stability.ShockProfiles.ShootingDirection
open Complex Finset
namespace KS.Stability.ShockBox
def monoD (w d : ShockBox) (k l : ℕ) :=
  let left := (((realQ k).times (w.power (k-1))).times d).times (w.conj.power l)
  let right := (w.power k).times (((realQ l).times (w.conj.power (l-1))).times d.conj)
  left.plus right
theorem holds_monoD {w d : ShockBox} {v η : ℂ} (hw : w.Holds v) (hd : d.Holds η) (k l : ℕ) :
    (monoD w d k l).Holds (shockShotMonomial v η k l) := by
  simpa [monoD,shockShotMonomial] using holds_plus
    (holds_times (holds_times (holds_times (holds_real (k:ℚ)) (holds_power hw (k-1))) hd) (holds_power (holds_conj hw) l))
    (holds_times (holds_power hw k) (holds_times (holds_times (holds_real (l:ℚ)) (holds_power (holds_conj hw) (l-1))) (holds_conj hd)))
def jet (T : Table) (z w : ShockBox) (j n : ℕ) :=
  finSum (n+2) fun k =>
    (((T n k.val).times (w.power k.val)).times (w.conj.power (n+1-k.val))).times
      ((modeBox z n k.val).neg.power j)
def diffJet (T : Table) (z w d : ShockBox) (j n : ℕ) :=
  finSum (n+2) fun k => ((T n k.val).times ((modeBox z n k.val).neg.power j)).times
    (monoD w d k.val (n+1-k.val))
theorem holds_jet {T : Table} {ε : ℝ} {z w : ShockBox} {u v : ℂ} {N n : ℕ}
    (ht : Valid T ε u N) (hn : n<N) (hz : z.Holds u) (hw : w.Holds v) (j : ℕ) :
    (jet T z w j n).Holds (shockSpatialLayer ε u v j n 0) := by
  simp only [shockSpatialLayer,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  apply holds_finSum
  intro k
  exact holds_times (holds_times (holds_times (ht n hn k) (holds_power hw _))
    (holds_power (holds_conj hw) _)) (holds_power (holds_neg (holds_modeBox hz n k)) j)
theorem holds_diffJet {T : Table} {ε : ℝ} {z w d : ShockBox} {u v η : ℂ} {N n : ℕ}
    (ht : Valid T ε u N) (hn : n<N) (hz : z.Holds u) (hw : w.Holds v) (hd : d.Holds η) (j : ℕ) :
    (diffJet T z w d j n).Holds (shockShotDerivative ε u v η j n) := by
  apply holds_finSum
  intro k
  exact holds_times (holds_times (ht n hn k) (holds_power (holds_neg (holds_modeBox hz n k)) j))
    (holds_monoD hw hd _ _)
end KS.Stability.ShockBox