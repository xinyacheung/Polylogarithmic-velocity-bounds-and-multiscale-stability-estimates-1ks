import KS.Stability.FiniteIntervals.HLActualTerminalPrice
import KS.Stability.JointWalls.PhysicalReceiverWindow
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform terminal-window price for any true receiver of the selected
generation and its native mesh. Only the current amplitude is compared
to the fixed first-stop ceiling. -/
theorem joint_wall_terminal_receiver_grid {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (ha : 0<α) :
    ∃ Γ₀ m : ℝ,0≤Γ₀ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ) (w : JointWallPhysicalReceiverWindow φ hφ (scaleAmplitude V₀ (κ/2000)) n d α)
    (G : JointWallPhysicalReceiverGrid w) (pref Γ stop : ℝ),
    let A:=scaleAmplitude V₀ (κ/2000) n
    1≤V₀ → m≤A → A≤stop → 192≤pref → Γ₀≤Γ →
    ‖G.flow‖≤Real.exp (Γ*(2*stop)^(4/3:ℝ)/2*(w.b-w.a)) := by
  obtain ⟨Γ₀,m,gp,hm,go⟩:=finite_HL_actual_terminal_price hk hk₁ D1 budget ha
  refine ⟨Γ₀,m,gp,hm,?_⟩
  intro φ hφ V₀ n w G pref Γ stop A V1 active low pref0 price
  let k:=(2*A)^(1/3:ℝ)
  have ap:=zero_lt_one.trans (hm.trans_le active)
  have k1 : 1≤k:=Real.one_le_rpow (by linarith only [hm,active]) (by norm_num)
  have cube : k^3=2*A:=by
    dsimp only [k]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤2*A)]
    norm_num
  have P:=go V₀ n w.history G.t G.T G.U w.L w.D k pref Γ stop V1 active low k1 cube pref0 price G.ord
    (G.first.symm ▸ w.start) G.clock G.charts (by rw [G.first,G.last];exact w.wide) G.small
    (by rw [G.first,G.last];exact w.time) (by
      intro i v r rr x hx
      rw [←(G.charts i r rr).1,←(G.charts i r rr).2] at hx
      have lo:=G.first.symm.trans_le ((G.ord (Fin.zero_le i.castSucc)).trans (le_add_of_nonneg_right rr.1))
      have hi:=(add_le_add (le_refl (G.t i.castSucc)) rr.2).trans ((G.clock i).trans_le ((G.ord (Fin.le_last _)).trans_eq G.last))
      exact w.space v _ ⟨lo,hi⟩ x hx)
  have E:=P.2
  dsimp only at E
  rw [G.first,G.last] at E
  exact E
end KS.Stability