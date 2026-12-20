import KS.Stability.SeparatedScales.ForwardPhasePhysicalPayment
import KS.Stability.Ritz.ModeLedgerFrozenReference
open Set MeasureTheory Metric
namespace KS.Stability.ForwardPhase
open ShotIntegerCertificate RitzModeLedger

theorem joint_frozen_physical_rank :
    ∃ p∈closedBall centerP (1/10^10:ℝ),shotFull 0 z 0 p=1 ∧ shotFull 0 z 2 p=0 ∧
    ∃ Ct:ℝ,FrozenReference (profile p) Ct ∧ ForwardPhysicalRankPayment (profile p):=by
  obtain ⟨r,rl,ru,rt,p,hp,h0,h2,Ct,F⟩:=frozen_reference_at_root
  rw [pure_rate rl rt] at h0 h2 F
  simp only [one_pow,mul_one,mul_zero,add_zero] at h0 h2 F
  exact ⟨p,hp,h0,h2,Ct,F,qualified_physical_payment hp h0 h2⟩
end KS.Stability.ForwardPhase
