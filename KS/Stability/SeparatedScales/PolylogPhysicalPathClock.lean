import KS.Stability.SeparatedScales.PolylogPathTerminalModulus
import KS.Stability.SeparatedScales.PolylogPathClockPrice
import KS.Stability.PhysicalSpace.HeightLaw
import Mathlib.Analysis.Calculus.MeanValue
open Set MeasureTheory Filter
open scoped NNReal
namespace KS.Stability
/-- Fixed physical background and height gauge on the exact step
clock 2/M. Residual and slope assumptions can be checked on the actual
compact time window; the output is a uniform spatial oscillation. -/
theorem polylog_physical_path_clock (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s M T C D B : ℝ) (N : ℕ) (sp : 0<s) (mp : 0<M) (cp : 0≤C) (dp : 0≤D)
    (dm : D≤C*M^(7/8:ℝ)) (time : ((N+1:ℕ):ℝ)≤2+M*T) :
    let h := 2/M
    let t := fun i : ℕ => s+(i:ℝ)*h
    let H := fun i => physicalKSHeight φ hφ (t i)
    (∀ i<N+1,∀ x,|physicalKSHeightSlope φ hφ (t i) x|≤M) →
    (∀ x,|physicalKSHeightSlope φ hφ s x|≤B) →
    (∀ i<N+1,∀ y,|H (i+1) y-sInf (range (fun x => H i x+(y-x)^2/(2*h)))|≤D) →
    ∀ x y,|H (N+1) y-H (N+1) x|≤
      (B+4*(1+Real.log (2+M*T)/Real.log 2)*Real.sqrt C*M^(15/16:ℝ))*|y-x|+2*D := by
  intro h t H cap start err
  have hp : 0<h := by dsimp only [h]; positivity
  have pt (i : ℕ) : 0<t i := by dsimp only [t]; positivity
  have Der (i : ℕ) (x : ℝ) := (physicalKSHeight_derivative_laws φ hφ (pt i) x).1
  let R := fun i y => H (i+1) y-sInf (range (fun x => H i x+(y-x)^2/(2*h)))
  have eq (i : ℕ) (y : ℝ) : H (i+1) y=sInf (range (fun x => H i x+(y-x)^2/(2*h)))+R i y := by dsimp only [R]; ring
  have lip (i : ℕ) (hi : i<N+1) : LipschitzWith (⟨M,mp.le⟩ : ℝ≥0) (H i) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (Der i x).differentiableAt)
    intro x
    rw [(Der i x).deriv]
    exact_mod_cast (cap i hi x)
  have path := polylog_path_terminal_modulus H R N h M D B hp mp.le dp
    (fun i _ => continuous_iff_continuousAt.mpr fun x => (Der i x).continuousAt)
    (fun i hi x y => (lip i hi).dist_le_mul x y)
    (fun x => ⟨_,Der 0 x,by simpa only [t,Nat.cast_zero,zero_mul,add_zero] using start x⟩)
    (fun i _ => eq i) err
  have fee := polylog_path_clock_price (N+1) (Nat.succ_pos _) M T C D mp cp dp dm time
  intro x y
  exact (path.2 x y).trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl fee) (abs_nonneg _)) le_rfl)

end KS.Stability