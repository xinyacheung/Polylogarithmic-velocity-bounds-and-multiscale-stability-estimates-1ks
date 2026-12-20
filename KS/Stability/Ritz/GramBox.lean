import KS.Stability.Ritz.FiniteGramData
import KS.Stability.Ritz.MomentVerified7
import KS.Stability.Ritz.ModeSlotSound
open Complex Finset Metric
namespace KS.Stability.RitzGram

open ShotIntBox
/-- Fixed-point reciprocal. The residual is rounded outwards after the
candidate complex center has been multiplied by the entire denominator. -/
def inverse (b:ShotIntBox) : ShotIntBox :=
  let x:=b.re.mid
  let y:=b.im.mid
  let norm:=x*x+y*y
  let p:=shotScale
  let q:ShotIntBox:=⟨⟨p*p*x/norm,0⟩,⟨-(p*p*y)/norm,0⟩⟩
  let err:=((whole 1).add (b.mul q).neg).upper
  let rad:=p*err/b.lower+1
  ⟨⟨q.re.mid,rad⟩,⟨q.im.mid,rad⟩⟩

theorem inverse_holds (b:ShotIntBox) {w:ℂ} (h:b.Holds w) (lo:0<b.lower) :
    (inverse b).Holds w⁻¹ := by
  let x:=b.re.mid
  let y:=b.im.mid
  let N:=x*x+y*y
  let P:=shotScale
  let q:ShotIntBox:=⟨⟨P*P*x/N,0⟩,⟨-(P*P*y)/N,0⟩⟩
  let m:=P*((whole 1).add (b.mul q).neg).upper
  have pay:m≤b.lower*(m/b.lower+1):=by
    have H:=Int.emod_lt_of_pos m lo
    have E:=Int.emod_add_mul_ediv m b.lower
    linarith only [H,E]
  have ok:residualOK (whole 1) b (inverse b)=true:=by
    apply decide_eq_true
    exact ⟨lo,pay,pay⟩
  simpa only [Int.cast_one,one_div] using holds_residual (holds_whole 1) h ok

def powBox (b:ShotIntBox) : ℕ→ShotIntBox
  | 0=>whole 1
  | j+1=>(powBox b j).mul b
theorem powBox_holds {b:ShotIntBox} {v:ℂ} (h:b.Holds v) (j:ℕ) : (powBox b j).Holds (v^j) := by
  induction j with
  | zero=>simpa only [powBox,pow_zero,Int.cast_one] using holds_whole 1
  | succ j ih=>simpa only [powBox,pow_succ] using holds_mul ih h
def lapBox (n k j:ℕ) : ShotIntBox :=
  (whole (j.factorial:ℤ)).mul (powBox (inverse (ritzMode n k)) (j+1))

theorem lapBox_holds {r ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    (n k j:ℕ) (lo:0<(ritzMode n k).lower) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    (lapBox n k j).Holds ((j.factorial:ℂ)/ritzRate z n k^(j+1)) := by
  intro z
  have h:=inverse_holds _ (ritzMode_holds ep small rl ru rt n k) lo
  simpa only [lapBox,z,Int.cast_natCast,inv_pow,div_eq_mul_inv] using holds_mul (holds_whole (j.factorial:ℤ)) (powBox_holds h (j+1))

def pairBox (a c:ShotIntBox) (n k m l j:ℕ) : ShotIntBall :=
  let plus:=((a.mul c).mul (lapBox (n+m) (k+l) j)).re
  let refl:=((a.mul c.conj).mul (lapBox (n+m) (k+(m-l)) j)).re
  (plus.add refl).rationalScale 1 2

theorem reflected_rate (z:ℂ) {m l:ℕ} (hl:l≤m) :
    ritzRate z m (m-l)=starRingEnd ℂ (ritzRate z m l) := by
  simp [ritzRate,Nat.sub_sub_self hl,map_add,map_mul,add_comm]
theorem pairBox_holds {r ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    {a c:ShotIntBox} {A C:ℂ} (aH:a.Holds A) (cH:c.Holds C)
    (n k m l j:ℕ) (hk:k≤n) (hl:l≤m) (lp:0<(ritzMode (n+m) (k+l)).lower) (lm:0<(ritzMode (n+m) (k+(m-l))).lower) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    (pairBox a c n k m l j).Holds (RitzFiniteFields.pairMoment A (ritzRate z n k) C (ritzRate z m l) j) := by
  intro z
  have u:=lapBox_holds ep small rl ru rt (n+m) (k+l) j lp
  have v:=lapBox_holds ep small rl ru rt (n+m) (k+(m-l)) j lm
  change (lapBox (n+m) (k+l) j).Holds ((j.factorial:ℂ)/ritzRate z (n+m) (k+l)^(j+1)) at u
  change (lapBox (n+m) (k+(m-l)) j).Holds ((j.factorial:ℂ)/ritzRate z (n+m) (k+(m-l))^(j+1)) at v
  rw [ritz_rate_add _ hk hl] at u
  rw [ritz_rate_add _ hk (Nat.sub_le _ _),reflected_rate _ hl] at v
  have U:=(holds_mul (holds_mul aH cH) u).1
  have V:=(holds_mul (holds_mul aH (holds_conj cH)) v).1
  have H:=ShotIntBall.rationalScale_holds (ShotIntBall.holds_add U V) 1 2 (by decide)
  simpa only [pairBox,show star C=starRingEnd ℂ C from rfl,Int.cast_one,Int.cast_ofNat,one_mul,RitzFiniteFields.pairMoment, mul_div_assoc] using H
end KS.Stability.RitzGram
