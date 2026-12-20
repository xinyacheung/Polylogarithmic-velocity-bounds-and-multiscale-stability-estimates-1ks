import KS.Stability.Reverse.MaterialSliceIntegrable
import KS.Stability.Reverse.ProtectedDeepCoefficient
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Integrate the protected deep coefficient against the genuine conjugated
mass. This also proves integrability of both curvature costs. -/
theorem macro_flank_integrate_mixed_reserve {C₄ C₂ : ℝ} (p₄ : 0≤C₄) (p₂ : 0≤C₂) {A D G₀ Y : ℝ → ℝ} (mA : Measurable A)
    (hY : MemLp Y 2 volume) (hD : Integrable (fun x => D x*(Y x)^2))
    (hG : Integrable (fun x => G₀ x*(Y x)^2)) {k : ℝ} (hk : 0≤k)
    (pay : ∀ᵐ x ∂volume,
      (C₄*A x^4+C₂*(deriv A x)^2+k)*(Y x)^2 ≤ (3/16*D x+G₀ x)*(Y x)^2) :
    C₄*(∫ x,(A x^2*Y x)^2)+C₂*(∫ x,(deriv A x*Y x)^2)+k*(∫ x,(Y x)^2) ≤
      (3/16)*(∫ x,D x*(Y x)^2)+(∫ x,G₀ x*(Y x)^2) := by
  let Z := fun x => (A x^2*Y x)^2
  let L := fun x => (deriv A x*Y x)^2
  let R := fun x => (3/16:ℝ)*(D x*(Y x)^2)+G₀ x*(Y x)^2
  have I : Integrable R := (hD.const_mul (3/16:ℝ)).add hG
  have mz : AEStronglyMeasurable Z volume := ((mA.pow_const 2).aestronglyMeasurable.mul hY.aestronglyMeasurable).pow 2
  have ml : AEStronglyMeasurable L volume := ((aestronglyMeasurable_deriv A volume).mul hY.aestronglyMeasurable).pow 2
  have P : ∀ᵐ x ∂volume,C₄*Z x+C₂*L x+k*(Y x)^2≤R x := by
    filter_upwards [pay] with x hx
    dsimp only [Z,L,R]
    convert hx using 1 <;> ring
  have zP : Integrable (fun x => C₄*Z x) := by
    apply I.mono' (aestronglyMeasurable_const.mul mz)
    filter_upwards [P] with x hx
    have z : 0≤Z x := sq_nonneg _
    have l : 0≤L x := sq_nonneg _
    change ‖C₄*Z x‖≤R x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg p₄ z)]
    linarith only [hx,mul_nonneg p₂ l,mul_nonneg hk (sq_nonneg (Y x))]
  have lP : Integrable (fun x => C₂*L x) := by
    apply I.mono' (aestronglyMeasurable_const.mul ml)
    filter_upwards [P] with x hx
    have z : 0≤Z x := sq_nonneg _
    have l : 0≤L x := sq_nonneg _
    change ‖C₂*L x‖≤R x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg p₂ l)]
    linarith only [hx,mul_nonneg p₄ z,mul_nonneg hk (sq_nonneg (Y x))]
  have m := hY.integrable_sq.const_mul k
  have B := integral_mono_ae ((zP.add lP).add m) I P
  change (∫ x,(C₄*Z x+C₂*L x)+k*(Y x)^2)≤∫ x,(3/16:ℝ)*(D x*(Y x)^2)+G₀ x*(Y x)^2 at B
  have zL : Integrable (fun x => C₄*Z x+C₂*L x) := zP.add lP
  rw [integral_add zL m,integral_add zP lP,integral_add (hD.const_mul _) hG] at B
  simp only [integral_const_mul] at B
  change C₄*(∫ x,Z x)+C₂*(∫ x,L x)+k*(∫ x,(Y x)^2)≤_
  linarith only [B]

end KS.Stability
