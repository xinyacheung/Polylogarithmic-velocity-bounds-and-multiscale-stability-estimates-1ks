import KS.Stability.Clamped.DaviesCellGeometry
import KS.Stability.PhysicalSpace.WindowMass

open Set Filter MeasureTheory
open scoped ENNReal
namespace KS.Stability

theorem davies_energy_norm (m z : ℝ) (f : L2) (hf : star f = f) :
    let w := daviesWeight m z
    let ψ := fun x => (Real.sqrt (w x) : ℂ)
    ‖weightMul ψ (davies_sqrt_weight m z).1 f‖^2 = ∫ x, w x*(f x).re^2 := by
  intro w ψ
  rw [l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [weight_mul_ae ψ (davies_sqrt_weight m z).1 f,
    (star_eq_self_iff_ae_im_eq_zero f).mp hf] with x hx hI
  rw [hx,norm_mul,mul_pow,Complex.sq_norm,Complex.normSq_apply]
  have hψ : (ψ x).re = Real.sqrt (w x) := rfl
  have hψ' : (ψ x).im = 0 := rfl
  rw [hψ,hψ',Complex.sq_norm,Complex.normSq_apply,hI]
  nlinarith only [Real.sq_sqrt (davies_weight_caps m z |>.2 x |>.1.le),
    congrArg (fun q : ℝ => q*((f x).re)^2) (Real.sq_sqrt (davies_weight_caps m z |>.2 x |>.1.le))]

end KS.Stability