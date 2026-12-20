import KS.Stability.Estimates.PiecewisePhysicalDavies
import KS.Stability.PhysicalSpace.ActualChildGraphRate
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The early clamped history carries no ancestor observation. Its real
slope cap on the actual root tube gives the rough polynomial logarithmic
price before the large-age observations can be installed. -/
theorem joint_wall_physical_root_entrance {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {Mder : ℝ} {L R : ℝ → ℝ} {a b : ℝ} {S : WallOp}
    (flow : WallFlow φ hφ Mder L R a b S) (u M d J : ℝ) (ha : 0<a) (_hab : a≤b) (Mone : 1≤M) (_Jpos : 0≤J)
    (wide : ∀ t∈Icc a b,L t<R t) (amp : ∀ t∈Icc a b,∀ x∈Icc (L t) (R t),|physicalKSHeightSlope φ hφ t x-u|≤M)
    (duration : b-a≤J*M^(d+2)) :
    ‖S‖≤Real.exp (129/2*J*M^(d+10/3)) := by
  let k := M^((3:ℝ)⁻¹)
  have mpos := zero_lt_one.trans_le Mone
  have hk : 1≤k := Real.one_le_rpow Mone (by positivity)
  have cube : k^3=M := Real.rpow_inv_natCast_pow mpos.le (by decide)
  have fourth : k^4=M^(4/3:ℝ) := by
    dsimp only [k]
    rw [←Real.rpow_natCast _ 4,←Real.rpow_mul mpos.le]
    norm_num
  have power : M^(4/3:ℝ)*M^(d+2)=M^(d+10/3) := by rw [←Real.rpow_add mpos];congr 1;ring
  have time := mul_le_mul_of_nonneg_left duration (show 0≤129*M^(4/3:ℝ) by positivity)
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro f
  have H := piecewise_physical_davies flow 0 u 0 k hk (by simpa only [abs_zero] using zero_le_one.trans hk) ha wide
    (by simpa only [cube] using amp) f
  simp only [wallObservation,zero_mul,Real.exp_zero,one_smul,cell_exp_zero,fourth] at H
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp
  apply H.trans
  rw [mul_pow,sq (Real.exp _),←Real.exp_add,mul_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  rw [←power]
  linarith only [time]
end KS.Stability
