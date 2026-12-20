import KS.Stability.Estimates.WholeLineWeakFlux
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- The good-core perturbation may be allocated an arbitrarily small
part of the genuine whole-cell curvature using the same signed flux. -/
theorem reverse_joint_mixed_slope_spending (A Y : ℝ → ℝ) (ε : ℝ) (hε : 0<ε) {K : NNReal} (hA : LipschitzWith K A)
    (hY : Differentiable ℝ Y) (hY₂ : ∀ᵐ x ∂volume, DifferentiableAt ℝ (deriv Y) x)
    (hYac : ∀ a c, AbsolutelyContinuousOnInterval Y a c)
    (hY₁ac : ∀ a c, AbsolutelyContinuousOnInterval (deriv Y) a c)
    (hZ : MemLp (fun x => A x ^ 2 * Y x) 2 volume)
    (hH : MemLp (fun x => deriv A x * Y x) 2 volume)
    (hT : MemLp (fun x => A x * deriv Y x) 2 volume)
    (hY₁ : MemLp (deriv Y) 2 volume) (hD : MemLp (deriv (deriv Y)) 2 volume) :
    (∫ x, (A x * deriv Y x)^2) ≤ ε*(∫ x, (deriv (deriv Y) x)^2) +
      ε⁻¹ * (∫ x, (A x ^ 2 * Y x)^2) + 4 * (∫ x, (deriv A x * Y x)^2) := by
  let Z := fun x => A x^2 * Y x
  let H := fun x => deriv A x * Y x
  let T := fun x => A x * deriv Y x
  let D := deriv (deriv Y)
  let f := fun x => Z x * deriv Y x
  let df := fun x => (T x)^2 + Z x * D x + 2 * (H x * T x)
  have prod {u v : ℝ → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
      Integrable (fun x => u x * v x) volume := memLp_one_iff_integrable.mp (hu.fun_mul hv)
  have hs {u : ℝ → ℝ} (hu : MemLp u 2 volume) : Integrable (fun x => (u x)^2) volume :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have hdf : Integrable df volume := ((hs hT).add (prod hZ hD)).add ((prod hH hT).const_mul 2)
  have hflux : (∫ x, df x) = 0 := by
    apply whole_line_weak_flux f df (prod hZ hY₁) hdf
    · intro a c
      have h := hA.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := c)
      simpa only [f,Z,sq] using (((h.fun_mul h).fun_mul (hYac a c)).fun_mul (hY₁ac a c))
    · filter_upwards [hA.ae_differentiableAt_real,hY₂] with x hx hx'
      have he := ((((hx.hasDerivAt.pow 2).mul (hY x).hasDerivAt).mul hx'.hasDerivAt)).deriv
      change deriv (A^2 * Y * deriv Y) x = _
      rw [he]
      simp only [df,T,H,Z,D,Pi.mul_apply,Pi.pow_apply]
      ring
  have hpoint (x : ℝ) : (T x)^2 ≤ 2*df x + ε*(D x)^2 + ε⁻¹*(Z x)^2 + 4*(H x)^2 := by
    dsimp only [df]
    have h : 0≤ε*(D x)^2+ε⁻¹*(Z x)^2+2*(Z x*D x) := by
      apply nonneg_of_mul_nonneg_right _ hε
      field_simp [hε.ne']
      nlinarith only [sq_nonneg (ε*D x+Z x)]
    nlinarith only [h,sq_nonneg (T x+2*H x)]
  have h₀ := hdf.const_mul 2
  have h₁ := (hs hD).const_mul ε
  have h₂ := (hs hZ).const_mul ε⁻¹
  have h₃ := (hs hH).const_mul 4
  have h := integral_mono (hs hT) (((h₀.add h₁).add h₂).add h₃) hpoint
  change (∫ x, (T x)^2) ≤ ∫ x, 2*df x + ε*(D x)^2 + ε⁻¹*(Z x)^2 + 4*(H x)^2 at h
  have hadd (u v w z : ℝ → ℝ) (hu : Integrable u) (hv : Integrable v)
      (hw : Integrable w) (hz : Integrable z) :
      (∫ x, u x + v x + w x + z x) = (∫ x, u x)+(∫ x, v x)+(∫ x, w x)+∫ x, z x := by
    rw [integral_add (f := fun x => u x+v x+w x) ((hu.add hv).add hw) hz,
      integral_add (f := fun x => u x+v x) (hu.add hv) hw, integral_add hu hv]
  rw [hadd (fun x => 2*df x) (fun x => ε*(D x)^2) (fun x => ε⁻¹*(Z x)^2)
    (fun x => 4*(H x)^2) h₀ h₁ h₂ h₃] at h
  simp only [integral_const_mul,hflux,mul_zero,zero_add] at h
  change (∫ x, (T x)^2) ≤ ε*(∫ x, (D x)^2) + ε⁻¹*(∫ x, (Z x)^2) + 4*(∫ x, (H x)^2)
  linarith


end KS.Stability