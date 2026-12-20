import KS.Stability.Estimates.MovingUntiltedEnergy
import KS.Stability.Estimates.StrengthenedDaviesGraph
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ClampedEvolution φ hφ s l d v e M f)
/-- The actual observation speed u can differ from either wall speed.
Both the dissipated graph and the original terminal trace are retained. -/
theorem moving_untilted_reserved (hs : 0<s) (hd : ∀ t,0<d t) (u k : ℝ) (hk : 1≤k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val)-u|≤k^3) :
    let θ := projIcc 0 T.val T.property
    let E := fun r => ‖W.path (θ r)‖^2
    let D := fun r => (d (θ r))⁻¹^4*‖W.curvature r‖^2
    ∀ b ∈ Icc 0 T.val,E b+(∫ r in 0..b,D r+k^4*E r)≤‖f‖^2*Real.exp (129*k^4*b) := by
  intro θ E D
  have wu (z : CellL2) : Continuous (fun r => inner ℝ (W.path (θ r)) z) :=
    (W.weakContinuous z).comp (continuous_projIcc (h := T.property))
  have hi : IntervalIntegrable E volume 0 T.val :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mpr (actual_clamped_path_memLp W).norm.integrable_sq
  have dz : IntervalIntegrable D volume 0 T.val :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mpr (width_curvature_integrable d hd W.curvature)
  have he := moving_untilted_energy W hs hd u k hk hU
  have H := strengthened_davies_graph (fun r => W.path (θ r)) D T.val (128*k^4) (k^4) T.property
    (by positivity) (by positivity) wu hi dz (fun r => by dsimp [D]; positivity) (fun t ht h => he 0 t le_rfl ht h)
  have h0 : W.path (θ 0)=f := by
    dsimp only [θ]
    rw [projIcc_of_mem T.property ⟨le_rfl,T.property⟩]
    exact W.initial
  intro b hb
  have h := H b hb
  rw [h0,show 128*k^4+k^4=129*k^4 by ring] at h
  exact h
end KS.Stability