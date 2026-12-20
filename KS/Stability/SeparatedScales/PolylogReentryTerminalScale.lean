import KS.Stability.SeparatedScales.PolylogReentryStopPrice
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter Real
open scoped Topology
namespace KS.Stability
/-- Uniform in the stopping index. The gain 401/1500 is positive after
paying the physical mass radius and the loss of all contraction levels. -/
theorem polylog_reentry_terminal_scale {d c F K δ : ℝ} (dp : 0<d) (cp : 0<c)
    (kp : 0<K) (δp : 0<δ) (small : d≤c^100) :
    ∀ᶠ M : ℝ in atTop, let r := M^(-(1/3:ℝ))
                         let B := K*M^(599/1500:ℝ)
                         ∀ n : ℕ,(d*(c*d^5))^n*B≤F → d^n*(r*B)≤δ := by
  have dec := (tendsto_rpow_neg_atTop (show (0:ℝ)<401/1500 by norm_num)).const_mul (F^100*K^501)
  rw [mul_zero] at dec
  filter_upwards [eventually_gt_atTop (0:ℝ),dec.eventually_lt_const (pow_pos δp 601)] with M mp fee
  intro r B n stop
  have G := polylog_reentry_stop_price dp cp (show 0<B by dsimp [B]; positivity)
    (show 0<r by exact Real.rpow_pos_of_pos mp _) small n stop
  have power : r^601*B^501=K^501*M^(-(401/1500:ℝ)) := by
    dsimp only [r,B]
    rw [mul_pow,←Real.rpow_mul_natCast mp.le,←Real.rpow_mul_natCast mp.le]
    rw [mul_left_comm,←Real.rpow_add mp]
    norm_num
  have upper : (d^n*(r*B))^601≤δ^601 := by
    calc _ ≤ F^100*(r^601*B^501) := by simpa only [mul_assoc] using G
         _ = (F^100*K^501)*M^(-(401/1500:ℝ)) := by rw [power,mul_assoc]
         _ ≤ _ := fee.le
  exact le_of_not_gt (fun h => (not_lt_of_ge upper) (pow_lt_pow_left₀ h δp.le (by decide)))
end KS.Stability