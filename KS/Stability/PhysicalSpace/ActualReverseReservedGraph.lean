import KS.Stability.Clamped.ReverseActualExponentialEnergy
import KS.Stability.Estimates.StrengthenedDaviesGraph

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left d v M : ℝ} {f : CellL2}
  (W : ReverseClampedEvolution φ hφ s (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) v 0 M f)

/-- A true finite Galilean window. The frequency cap k controls physical
drift and physical exponential frequency, not reference-cell coefficients.
The solution's original slope-cap parameter M does not enter the rate. -/
theorem actual_reverse_reserved_graph (hs : 0<s) (hd : 0<d)
    (β k : ℝ) (hk : 1≤k) (hβ : |β|≤d*k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3) :
    let θ := projIcc 0 T.val T.property
    let E := fun r => ‖cellExp β (W.agePath (θ r))‖^2
    let Z := reverseWeightCurvature W (cellExpC β)
      (β • cellExpC β) (β^2 • cellExpC β)
    ∀ b ∈ Icc 0 T.val, E b+(∫ r in 0..b,d⁻¹^4*‖Z r‖^2+k^4*E r) ≤
      ‖cellExp β f‖^2*Real.exp ((128*k^4+k^4)*b) := by
  intro θ E Z
  let u := fun r => cellExp β (W.agePath (θ r))
  have wu (z : CellL2) : Continuous (fun r => inner ℝ (u r) z) := by
    have H := (W.weakContinuous ((ContinuousLinearMap.adjoint (cellExp β)) z)).comp
      (continuous_projIcc (h := T.property))
    exact H.congr (fun r => ContinuousLinearMap.adjoint_inner_right _ _ _)
  have he := fixed_clm_time_memLp (cellExp β) _ (reverse_age_path_memLp W)
  have hE : IntervalIntegrable E volume 0 T.val := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mpr
    ((memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mp he)
  have hZ : Integrable (fun r => ‖Z r‖^2) (volume : Measure ℝ) := (Lp.memLp Z).norm.integrable_sq
  have H := reverse_actual_exponential_energy W hs hd β k hk hβ hU
  have K := strengthened_davies_graph u (fun r => d⁻¹^4*‖Z r‖^2) T.val (128*k^4) (k^4) T.property
    (by positivity) (by positivity) wu hE (hZ.const_mul _).intervalIntegrable (fun r => by positivity) (fun t ht h => H 0 t le_rfl ht h)
  have hzero : u 0=cellExp β f := by
    dsimp only [u,θ]
    rw [projIcc_of_mem T.property ⟨le_rfl,T.property⟩]
    exact congrArg (cellExp β) W.terminal
  intro b hb
  have result := K b hb
  rw [hzero] at result
  exact result
end KS.Stability