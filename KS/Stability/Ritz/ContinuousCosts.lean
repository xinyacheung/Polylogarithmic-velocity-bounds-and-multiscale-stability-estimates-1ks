import KS.Stability.Ritz.GramBound
import KS.Stability.Ritz.GramMasses
import KS.Stability.Ritz.GramLow00
import KS.Stability.Ritz.GramLow01
import KS.Stability.Ritz.GramLow02
import KS.Stability.Ritz.GramLow03
import KS.Stability.Ritz.GramLow04
import KS.Stability.Ritz.GramLow05
import KS.Stability.Ritz.GramLow06
import KS.Stability.Ritz.GramLow07
import KS.Stability.Ritz.GramLow08
import KS.Stability.Ritz.GramLow09
import KS.Stability.Ritz.GramLow10
import KS.Stability.Ritz.GramLow11
open Set MeasureTheory Metric
namespace KS.Stability.RitzGram
open RitzFiniteFields
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem certified_fees :
    fee .y .y 0≤0.052 ∧ fee .v .v 0≤0.287 ∧
    fee .t .t 0+2*fee .t .y 1+fee .y .y 2≤0.302 ∧
    fee .q .q 0+2*fee .q .v 1+fee .v .v 2≤0.842 ∧
    fee .y .y 1+fee .q .q 1+fee .q .v 2+fee .v .v 3/3≤0.925 := by
  norm_num [fee,Nat.factorial,shotScale,low_yy0,low_vv0,low_tt0,low_ty1,low_yy2,low_qq0,low_qv1,low_vv2,low_yy1,low_qq1,low_qv2,low_vv3,m_y.1,m_y.2,m_t.1,m_t.2,m_q.1,m_q.2,m_v.1,m_v.2]

theorem continuous_costs_at_argument {r ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ)) (odd:Bool) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let ζ:=shotArg p
    let V:=field z (ritzPotentialModes ε z ζ)
    let D:=field z (ritzSecondModes ε z ζ)
    let b:=shockRitzFreeRow V D odd
    let Y:=field z (col ε z ζ .y)
    let Q:=field z (col ε z ζ .q)
    let P:=field z (col ε z ζ .v)
    let M:=fun x:ℝ=>x*(Y x)^2+x*(Q x)^2+x^2*Q x*P x+(x^3/3)*(P x)^2
    (∫ x,(b x)^2 ∂ritzHalfMeasure)≤(if odd then 0.302 else 0.052) ∧
    (∫ x,(deriv b x)^2 ∂ritzHalfMeasure)≤(if odd then 0.842 else 0.287) ∧
    Integrable M ritzHalfMeasure ∧ (∫ x,M x ∂ritzHalfMeasure)≤0.925 := by
  intro z ζ V D b Y Q P M
  obtain ⟨B,C,I,H⟩:=actual_gram_costs ε z ζ (by change 0<r/2;linarith) odd
  let G:=gram ε z ζ
  have E (a c:Col) (j:ℕ):G a c j≤fee a c j:=gram_le_fee ep small rl ru rt hp a c j
  obtain ⟨u,v,w,q,m⟩:=certified_fees
  refine ⟨?_,?_,I,?_⟩
  · rw [B];cases odd
    · exact (E .y .y 0).trans u
    · change G .t .t 0+2*G .t .y 1+G .y .y 2≤0.302
      linarith only [w,E .t .t 0,E .t .y 1,E .y .y 2]
  · rw [C];cases odd
    · exact (E .v .v 0).trans v
    · change G .q .q 0+2*G .q .v 1+G .v .v 2≤0.842
      linarith only [q,E .q .q 0,E .q .v 1,E .v .v 2]
  · rw [H];linarith only [m,E .y .y 1,E .q .q 1,E .q .v 2,E .v .v 3]
end KS.Stability.RitzGram
