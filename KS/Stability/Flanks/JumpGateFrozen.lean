import KS.Stability.Flanks.JumpGateFamily
import KS.Stability.Ritz.ModeLedgerFrozenReference
import KS.Stability.Reverse.JointTrueShockPhaseBudget
namespace KS.Stability.RitzModeLedger

theorem FrozenReference.live_gate_family {Φ:ℝ→ℝ} {Ct:ℝ} (f:FrozenReference Φ Ct) :
    MacroFlankLiveGateFamily Φ := by
  have eq:=f.odd 0
  rw [neg_zero] at eq
  have c:Φ 0=0:=by linarith
  exact macro_flank_live_gate_family Φ (by norm_num : (0:ℝ)≤31/25) f.regular.continuous f.amplitude
    (reverse_joint_shock_phase_budget Φ f.regular.continuous c f.far).2.1

end KS.Stability.RitzModeLedger
