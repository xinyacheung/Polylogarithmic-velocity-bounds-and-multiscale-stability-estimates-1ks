import KS.Stability.Reverse.MaterialSliceIntegrable
import KS.Stability.Reverse.ProtectedDeepCoefficient
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Integrate the protected deep coefficient against the genuine conjugated
mass. This also proves integrability of both curvature costs. -/
theorem reverse_integrate_deep_cost {A D G₀ Y : ℝ → ℝ} (mA : Measurable A)
    (hY : MemLp Y 2 volume) (hD : Integrable (fun x => D x*(Y x)^2))
    (hG : Integrable (fun x => G₀ x*(Y x)^2)) {k : ℝ} (hk : 0≤k)
    (pay : ∀ᵐ x ∂volume,
      (513*A x^4+34*(deriv A x)^2+k)*(Y x)^2 ≤ (D x/8+G₀ x)*(Y x)^2) :
    513*(∫ x,(A x^2*Y x)^2)+34*(∫ x,(deriv A x*Y x)^2)+k*(∫ x,(Y x)^2) ≤
      (∫ x,D x*(Y x)^2)/8+(∫ x,G₀ x*(Y x)^2) := by
  let Z := fun x => (A x^2*Y x)^2
  let L := fun x => (deriv A x*Y x)^2
  let R := fun x => (8:ℝ)⁻¹*(D x*(Y x)^2)+G₀ x*(Y x)^2
  have I : Integrable R := (hD.const_mul (8:ℝ)⁻¹).add hG
  have mz : AEStronglyMeasurable Z volume := ((mA.pow_const 2).aestronglyMeasurable.mul hY.aestronglyMeasurable).pow 2
  have ml : AEStronglyMeasurable L volume := ((aestronglyMeasurable_deriv A volume).mul hY.aestronglyMeasurable).pow 2
  have P : ∀ᵐ x ∂volume,513*Z x+34*L x+k*(Y x)^2≤R x := by
    filter_upwards [pay] with x hx
    dsimp only [Z,L,R]
    convert hx using 1 <;> ring
  have zP : Integrable (fun x => 513*Z x) := by
    apply I.mono' (aestronglyMeasurable_const.mul mz)
    filter_upwards [P] with x hx
    have z : 0≤Z x := sq_nonneg _
    have l : 0≤L x := sq_nonneg _
    change ‖513*Z x‖≤R x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) z)]
    linarith only [hx,l,mul_nonneg hk (sq_nonneg (Y x))]
  have lP : Integrable (fun x => 34*L x) := by
    apply I.mono' (aestronglyMeasurable_const.mul ml)
    filter_upwards [P] with x hx
    have z : 0≤Z x := sq_nonneg _
    have l : 0≤L x := sq_nonneg _
    change ‖34*L x‖≤R x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) l)]
    linarith only [hx,z,mul_nonneg hk (sq_nonneg (Y x))]
  have m := hY.integrable_sq.const_mul k
  have B := integral_mono_ae ((zP.add lP).add m) I P
  change (∫ x,(513*Z x+34*L x)+k*(Y x)^2)≤∫ x,(8:ℝ)⁻¹*(D x*(Y x)^2)+G₀ x*(Y x)^2 at B
  have zL : Integrable (fun x => 513*Z x+34*L x) := zP.add lP
  rw [integral_add zL m,integral_add zP lP,integral_add (hD.const_mul _) hG] at B
  simp only [integral_const_mul] at B
  change 513*(∫ x,Z x)+34*(∫ x,L x)+k*(∫ x,(Y x)^2)≤_
  linarith only [B]
end KS.Stability
