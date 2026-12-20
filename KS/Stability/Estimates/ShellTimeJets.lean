import KS.Stability.PhysicalSpace.ActualDaviesShellCost
import KS.Stability.Clamped.FixedWeightEnergy
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem two_tilt_norm_memLp (L R : C(ℝ,ℝ)) (p : ℝ → CellL2) (hp : MemLp p 2 (timeMeasure T)) :
    MemLp (fun r => twoTiltNorm L R (p r)) 2 (timeMeasure T) := by
  let a : C(ℝ,ℝ) := ⟨fun y => Real.exp (L y),Real.continuous_exp.comp L.continuous⟩
  let b : C(ℝ,ℝ) := ⟨fun y => Real.exp (R y),Real.continuous_exp.comp R.continuous⟩
  exact (fixed_clm_time_memLp (cellMulC a) p hp).norm.add (fixed_clm_time_memLp (cellMulC b) p hp).norm
theorem child_jet_norm_memLp (d : ℝ) (p p1 p2 : ℝ → CellL2)
    (hp : MemLp p 2 (timeMeasure T)) (h1 : MemLp p1 2 (timeMeasure T)) (h2 : MemLp p2 2 (timeMeasure T)) :
    MemLp (fun r => childJetNorm d (p r) (p1 r) (p2 r)) 2 (timeMeasure T) := by
  unfold childJetNorm
  simp only [div_eq_mul_inv]
  exact (hp.norm.add (h1.norm.mul_const d⁻¹)).add (h2.norm.mul_const (d^2)⁻¹)
theorem mother_jet_norm_memLp (L R : C(ℝ,ℝ)) (d k : ℝ) (p p1 p2 : ℝ → CellL2)
    (hp : MemLp p 2 (timeMeasure T)) (h1 : MemLp p1 2 (timeMeasure T)) (h2 : MemLp p2 2 (timeMeasure T)) :
    MemLp (fun r => motherJetNorm L R d k (p r) (p1 r) (p2 r)) 2 (timeMeasure T) := by
  unfold motherJetNorm
  simp only [div_eq_mul_inv]
  exact (((two_tilt_norm_memLp L R p hp).const_mul (k^2)).add
      ((two_tilt_norm_memLp L R p1 h1).mul_const d⁻¹)).add ((two_tilt_norm_memLp L R p2 h2).mul_const (d^2)⁻¹)
end KS.Stability