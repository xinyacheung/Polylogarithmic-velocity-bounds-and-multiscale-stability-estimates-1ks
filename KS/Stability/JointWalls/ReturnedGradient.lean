import KS.Stability.Estimates.WholeLineWeakFlux
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem joint_wall_returned_gradient (A Y : ℝ → ℝ)
    (dy : Differentiable ℝ Y) (d₂ : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x)
    (ac : ∀ a c,AbsolutelyContinuousOnInterval Y a c)
    (ac₁ : ∀ a c,AbsolutelyContinuousOnInterval (deriv Y) a c)
    (N : MemLp Y 2 volume) (N₁ : MemLp (deriv Y) 2 volume) (N₂ : MemLp (deriv (deriv Y)) 2 volume)
    (P : MemLp (fun x => A x*Y x) 2 volume) (Q : MemLp (fun x => A x^2*Y x) 2 volume) :
    (∫ x,(deriv Y x-A x*Y x)^2)≤(∫ x,(deriv (deriv Y) x)^2)/8+
      9*(∫ x,(Y x)^2)+(∫ x,(A x^2*Y x)^2) := by
  have intp := gradient_interpolation Y dy d₂ ac ac₁ N N₁ N₂
  have raw : MemLp (fun x => deriv Y x-A x*Y x) 2 volume := N₁.sub P
  have I := N₁.integrable_sq.const_mul (2:ℝ)
  have J := Q.integrable_sq
  have L := N.integrable_sq
  have top : Integrable (fun x => 2*(deriv Y x)^2+(A x^2*Y x)^2+(Y x)^2) := (I.add J).add L
  have b := integral_mono raw.integrable_sq top (fun x => show
    (deriv Y x-A x*Y x)^2≤2*(deriv Y x)^2+(A x^2*Y x)^2+(Y x)^2 by
      nlinarith only [sq_nonneg (deriv Y x+A x*Y x),sq_nonneg ((A x)^2*Y x-Y x)])
  have IJ : Integrable (fun x => 2*(deriv Y x)^2+(A x^2*Y x)^2) := I.add J
  rw [integral_add IJ L,integral_add I J,integral_const_mul] at b
  linarith only [intp,b]
end KS.Stability