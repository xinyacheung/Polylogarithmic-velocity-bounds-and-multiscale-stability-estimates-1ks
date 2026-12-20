import KS.Stability.Estimates.MotherJetShellSlots
import KS.Stability.PhysicalSpace.ActualShellJetUpper
open Set Filter MeasureTheory
namespace KS.Stability
/-- Each square-tested jet is paid by the curvature and the k^4 mass
already retained from the same weighted energy inequality. -/
theorem shell_graph_square (k a b c D : ℝ) (hk : 1≤k) (hd : 0≤D)
    (hb : b^2≤D+3*k^2*a^2) (hc : c^2≤9*D+9*k^4*a^2) :
    (k^2*a+b+c)^2≤39*(D+k^4*a^2) := by
  have K : k^2≤k^4 := by
    calc k^2 ≤ k^2*k^2 := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hk)
         _ = _ := by ring
  have H : (k^2*a+b+c)^2≤3*((k^2*a)^2+b^2+c^2) := by
    nlinarith only [sq_nonneg (k^2*a-b),sq_nonneg (b-c),sq_nonneg (k^2*a-c)]
  nlinarith only [H,hb,hc,mul_le_mul_of_nonneg_right K (sq_nonneg a),hd]
theorem shell_graph_pair_square (u v A B : ℝ) (hu : u^2≤39*A) (hv : v^2≤39*B) :
    (u+v)^2≤78*(A+B) := by nlinarith only [hu,hv,sq_nonneg (u-v)]
theorem unweighted_shell_graph_square (k a b c D : ℝ) (hk : 1≤k) (hd : 0≤D)
    (ha : 0≤a) (hb0 : 0≤b) (hc0 : 0≤c) (hb : b^2≤D+3*k^2*a^2) (hc : c^2≤9*D+9*k^4*a^2) :
    (a+b+c)^2≤39*(D+k^4*a^2) := by
  have h : a≤k^2*a := le_mul_of_one_le_left ha (one_le_pow₀ hk)
  exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add h le_rfl) le_rfl) 2).trans
    (shell_graph_square k a b c D hk hd hb hc)
end KS.Stability