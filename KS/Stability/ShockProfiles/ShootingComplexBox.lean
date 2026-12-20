import KS.Stability.ShockProfiles.ShootingBall
open Complex
namespace KS.Stability
structure ShockBox where
  re : ShockBall
  im : ShockBall
  deriving DecidableEq, Repr
namespace ShockBox
def Holds (a : ShockBox) (z : ℂ) : Prop := a.re.Holds z.re ∧ a.im.Holds z.im
def realQ (q : ℚ) : ShockBox := ⟨.exactQ q,.exactQ 0⟩
def exactC (a b : ℚ) : ShockBox := ⟨.exactQ a,.exactQ b⟩
def plus (a b : ShockBox) : ShockBox := ⟨a.re.add b.re,a.im.add b.im⟩
def conj (a : ShockBox) : ShockBox := ⟨a.re,a.im.neg⟩
def neg (a : ShockBox) : ShockBox := ⟨a.re.neg,a.im.neg⟩
def scale (a : ShockBox) (c : ShockBall) : ShockBox := ⟨a.re.mul c,a.im.mul c⟩
def times (a b : ShockBox) : ShockBox :=
  ⟨(a.re.mul b.re).add (a.im.mul b.im).neg,(a.re.mul b.im).add (a.im.mul b.re)⟩
def recip (a : ShockBox) : Option ShockBox :=
  let d := (a.re.mul a.re).add (a.im.mul a.im)
  if d.rad < abs d.mid then some (a.conj.scale d.inv) else none
def power (a : ShockBox) : ℕ→ShockBox
  | 0 => realQ 1
  | n+1 => (power a n).times a
theorem holds_real (q : ℚ) : (realQ q).Holds (q:ℂ) := by
  constructor <;> simp [realQ,ShockBall.Holds,ShockBall.exactQ]
theorem holds_plus {a b : ShockBox} {z w : ℂ} (ha : a.Holds z) (hb : b.Holds w) : (a.plus b).Holds (z+w) :=
  ⟨ha.1.holds_add hb.1,ha.2.holds_add hb.2⟩
theorem holds_conj {a : ShockBox} {z : ℂ} (ha : a.Holds z) : a.conj.Holds (star z) :=
  ⟨ha.1,ha.2.holds_neg⟩
theorem holds_neg {a : ShockBox} {z : ℂ} (ha : a.Holds z) : a.neg.Holds (-z) :=
  ⟨ha.1.holds_neg,ha.2.holds_neg⟩
theorem holds_scale {a : ShockBox} {b : ShockBall} {z : ℂ} {c : ℝ} (ha : a.Holds z) (hb : b.Holds c) :
    (a.scale b).Holds (z*(c:ℂ)) := by
  simpa only [Holds,scale,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add] using
    And.intro (ha.1.holds_mul hb) (ha.2.holds_mul hb)
theorem holds_times {a b : ShockBox} {z w : ℂ} (ha : a.Holds z) (hb : b.Holds w) : (a.times b).Holds (z*w) := by
  simpa only [Holds,times,Complex.mul_re,Complex.mul_im,sub_eq_add_neg] using
    And.intro ((ha.1.holds_mul hb.1).holds_add (ha.2.holds_mul hb.2).holds_neg)
      ((ha.1.holds_mul hb.2).holds_add (ha.2.holds_mul hb.1))
alias Holds.holds_conj := holds_conj
alias Holds.holds_scale := holds_scale
alias Holds.holds_times := holds_times
theorem holds_recip {a v : ShockBox} {z : ℂ} (ha : a.Holds z) (eq : a.recip=some v) : v.Holds z⁻¹ := by
  unfold recip at eq
  dsimp only at eq
  split at eq <;> try contradiction
  rename_i h
  obtain rfl := Option.some.inj eq
  have H := (ha.1.holds_mul ha.1).holds_add (ha.2.holds_mul ha.2)
  have out := ha.holds_conj.holds_scale (H.holds_inv h)
  simpa only [Complex.inv_def,Complex.normSq_apply,Complex.star_def] using out
theorem holds_power {a : ShockBox} {z : ℂ} (ha : a.Holds z) (n : ℕ) : (a.power n).Holds (z^n) := by
  induction n with
  | zero => simpa [power] using holds_real 1
  | succ n ih => exact ih.holds_times ha
end ShockBox

end KS.Stability