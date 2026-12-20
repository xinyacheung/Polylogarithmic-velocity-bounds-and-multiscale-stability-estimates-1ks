import KS.Stability.PhysicalSpace.FlankSamplingTime
import KS.Stability.Estimates.NaturalTimeAmplitude
import KS.Stability.MildFiniteStability

/-! # Preserving almost-everywhere amplitude bounds under L² convergence -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace KS.Stability.VelocityBounds

theorem physical_amplitude_closed_transfer (f : L2) (hf : star f = f)
    (H : ℕ → H1) (hH : ∀ n, star (h1ToL2 (H n)) = h1ToL2 (H n))
    (conv : Tendsto (fun n => h1D1 (H n)) atTop (𝓝 f))
    (t : ℝ≥0) (ht : 0 < t) (B : ℝ)
    (bound : ∀ n x, |physicalKSHeightSlope (H n) (hH n) t x| ≤ B) :
    ∀ᵐ x ∂volume, ‖((2 : ℝ) • globalSolution f hf t : L2) x‖ ≤ B := by
  let inits : ℕ → RealL2 := fun n => ⟨h1D1 (H n), h1D1_star_fixed (H n) (hH n)⟩
  let initial : RealL2 := ⟨f,hf⟩
  have hin : Tendsto inits atTop (𝓝 initial) := tendsto_subtype_rng.mpr conv
  let eval : RealL2 → L2 := fun z => (2 : ℝ) • finiteSlopeSolutionMap t z (terminalTime t)
  have he₀ : Continuous (fun z : RealL2 => finiteSlopeSolutionMap t z (terminalTime t)) :=
    (continuous_eval_const (terminalTime t)).comp (continuous_finiteSlopeSolutionMap t)
  have he : Continuous eval := by
    change Continuous (fun z : RealL2 => (2 : ℝ) • finiteSlopeSolutionMap t z (terminalTime t))
    exact (continuous_const : Continuous (fun _ : RealL2 => (2 : ℝ))).smul he₀
  have hc : Tendsto (fun n => (eval (inits n), B)) atTop (𝓝 (eval initial,B)) :=
    (he.continuousAt.tendsto.comp hin).prodMk_nhds tendsto_const_nhds
  have each (n : ℕ) : (eval (inits n),B) ∈ l2AmplitudeEpigraph := by
    change ∀ᵐ x ∂volume, ‖(eval (inits n)) x‖ ≤ B
    have eq : eval (inits n) = (2 : ℝ) • globalSolution (h1D1 (H n))
        (h1D1_star_fixed (H n) (hH n)) t := by
      unfold eval finiteSlopeSolutionMap
      rw [globalRestriction_terminalTime]
    rw [eq]
    have v : globalHeightTimeExtend (H n) (hH n) (t : ℝ) = globalHeight (H n) (hH n) t :=
      globalHeightTimeExtend_of_nonneg (H n) (hH n) (t : ℝ) (NNReal.coe_nonneg t)
    have jet : h1D1 (globalHeightTimeExtend (H n) (hH n) (t : ℝ)) =
        globalSolution (h1D1 (H n)) (h1D1_star_fixed (H n) (hH n)) t :=
      (congrArg h1D1 v).trans (globalHeight_slope (H n) (hH n) t)
    have slope := physicalKSHeightSlope_eq_twice_global_ae (H n) (hH n) (show 0 < (t : ℝ) from ht)
    dsimp only at slope
    rw [jet] at slope
    filter_upwards [slope,Lp.coeFn_smul (2 : ℝ)
      (globalSolution (h1D1 (H n)) (h1D1_star_fixed (H n) (hH n)) t)] with x hs hx
    let u := globalSolution (h1D1 (H n)) (h1D1_star_fixed (H n) (hH n)) t
    have hreal : u x = ((u x).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa only [Complex.ofReal_im] using hs.2
    rw [hx]
    change ‖(2 : ℂ) * u x‖ ≤ B
    rw [hreal, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real]
    calc
      |2 * (u x).re| = |physicalKSHeightSlope (H n) (hH n) t x| :=
        congrArg abs hs.1.symm
      _ ≤ B := bound n x
  have endmem := l2AmplitudeEpigraph_closed.mem_of_tendsto hc (.of_forall each)
  change ∀ᵐ x ∂volume, ‖(eval initial) x‖ ≤ B at endmem
  have eq : eval initial = (2 : ℝ) • globalSolution f hf t := by
    unfold eval finiteSlopeSolutionMap
    rw [globalRestriction_terminalTime]
  rwa [eq] at endmem

end KS.Stability.VelocityBounds
