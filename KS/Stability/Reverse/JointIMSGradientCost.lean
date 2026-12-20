import KS.Stability.Estimates.WholeLineWeakFlux
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_joint_ims_gradient_cost (Y : ℝ → ℝ)
    (hY : Differentiable ℝ Y) (hY₂ : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x)
    (hYac : ∀ a c,AbsolutelyContinuousOnInterval Y a c)
    (hY₁ac : ∀ a c,AbsolutelyContinuousOnInterval (deriv Y) a c)
    (h₀ : MemLp Y 2 volume) (h₁ : MemLp (deriv Y) 2 volume) (h₂ : MemLp (deriv (deriv Y)) 2 volume)
    (s ε : ℝ) (s₀ : 0≤s) (e₀ : 0<ε) :
    8*s*(∫ x,(deriv Y x)^2)+2*s*(∫ x,|deriv (deriv Y) x*Y x|)≤
      ε*(∫ x,(deriv (deriv Y) x)^2)+(25*s^2/ε)*(∫ x,(Y x)^2) := by
  let D := deriv (deriv Y)
  let P := deriv Y
  let F := fun x => Y x * P x
  let d := fun x => (P x)^2 + Y x * D x
  have hs {u : ℝ → ℝ} (hu : MemLp u 2 volume) : Integrable (fun x => (u x)^2) volume :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have hd : Integrable d volume := (hs h₁).add (memLp_one_iff_integrable.mp (h₀.fun_mul h₂))
  have hflux : (∫ x, d x) = 0 := by
    apply whole_line_weak_flux F d (memLp_one_iff_integrable.mp (h₀.fun_mul h₁)) hd
    · exact fun a c => (hYac a c).fun_mul (hY₁ac a c)
    · filter_upwards [hY₂] with x hx
      change deriv (Y * deriv Y) x = _
      rw [(((hY x).hasDerivAt).mul hx.hasDerivAt).deriv]
      dsimp only [d,P,D,Pi.mul_apply]
      ring
  have J := memLp_one_iff_integrable.mp (h₀.fun_mul (r := 1) h₂)
  have I : Integrable (fun x => |D x*Y x|) := by
    simpa only [Real.norm_eq_abs,mul_comm] using J.norm
  change (∫ x,P x^2+Y x*D x)=0 at hflux
  rw [integral_add h₁.integrable_sq J] at hflux
  have lower : (∫ x,-(Y x*D x))≤∫ x,|D x*Y x| :=
    integral_mono J.neg I (fun x => by change -(Y x*D x)≤|D x*Y x|;rw [mul_comm (Y x)];exact neg_le_abs _)
  rw [integral_neg] at lower
  have gr : (∫ x,P x^2)≤∫ x,|D x*Y x| := by linarith only [hflux,lower]
  have point (x : ℝ) : 10*s*|D x*Y x|≤ε*(D x)^2+(25*s^2/ε)*(Y x)^2 := by
    apply (mul_le_mul_iff_right₀ e₀).mp
    rw [abs_mul,←sq_abs (D x),←sq_abs (Y x)]
    field_simp [e₀.ne']
    nlinarith only [sq_nonneg (ε*|D x| - 5*s*|Y x|)]
  have M := integral_mono (I.const_mul (10*s)) ((h₂.integrable_sq.const_mul ε).add (h₀.integrable_sq.const_mul (25*s^2/ε))) point
  change (∫ x,10*s*|D x*Y x|)≤∫ x,ε*(D x)^2+(25*s^2/ε)*(Y x)^2 at M
  rw [integral_add (h₂.integrable_sq.const_mul ε) (h₀.integrable_sq.const_mul (25*s^2/ε)),integral_const_mul,
    integral_const_mul,integral_const_mul] at M
  change 8*s*(∫ x,P x^2)+2*s*(∫ x,|D x*Y x|)≤_
  linarith only [M,mul_le_mul_of_nonneg_left gr s₀]
end KS.Stability
