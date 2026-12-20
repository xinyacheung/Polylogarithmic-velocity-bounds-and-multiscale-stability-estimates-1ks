import KS.Stability.Estimates.WholeLineWeakFlux
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Returning from the conjugated curvature to the original physical jet
spends five curvature units and three copies of the already priced slope jets. -/
theorem joint_wall_returned_curvature (A Y : ℝ → ℝ) {K : ℝ≥0} (hA : LipschitzWith K A)
    (dy : Differentiable ℝ Y) (d₂ : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x)
    (ac : ∀ a c,AbsolutelyContinuousOnInterval Y a c)
    (ac₁ : ∀ a c,AbsolutelyContinuousOnInterval (deriv Y) a c)
    (hQ : MemLp (fun x => A x^2*Y x) 2 volume)
    (hL : MemLp (fun x => deriv A x*Y x) 2 volume)
    (hT : MemLp (fun x => A x*deriv Y x) 2 volume)
    (h₁ : MemLp (deriv Y) 2 volume) (hD : MemLp (deriv (deriv Y)) 2 volume) :
    let D := deriv (deriv Y)
    let T := fun x => A x*deriv Y x
    let Q := fun x => A x^2*Y x
    let L := fun x => deriv A x*Y x
    (∫ x,(D x-2*T x+Q x-L x)^2)≤5*(∫ x,(D x)^2)+
      3*(513*(∫ x,(Q x)^2)+34*(∫ x,(L x)^2)) := by
  intro D T Q L
  have mixed := mixed_slope_integral A Y hA dy d₂ ac ac₁ hQ hL hT h₁ hD
  have raw : MemLp (fun x => D x-2*T x+Q x-L x) 2 volume := ((hD.sub (hT.const_mul 2)).add hQ).sub hL
  let R := fun x => 4*(D x)^2+16*(T x)^2+4*(Q x)^2+4*(L x)^2
  have i₁ := hD.integrable_sq.const_mul (4:ℝ)
  have i₂ := hT.integrable_sq.const_mul (16:ℝ)
  have i₃ := hQ.integrable_sq.const_mul (4:ℝ)
  have i₄ := hL.integrable_sq.const_mul (4:ℝ)
  have ir : Integrable R := ((i₁.add i₂).add i₃).add i₄
  have maj := integral_mono raw.integrable_sq ir (fun x => show (D x-2*T x+Q x-L x)^2≤R x by
    dsimp only [R]
    nlinarith only [sq_nonneg (D x+2*T x),sq_nonneg (D x-Q x),sq_nonneg (D x+L x),
      sq_nonneg (-2*T x-Q x),sq_nonneg (-2*T x+L x),sq_nonneg (Q x+L x)])
  dsimp only [R] at maj
  have I : Integrable (fun x => 4*(D x)^2+16*(T x)^2) := i₁.add i₂
  have J : Integrable (fun x => 4*(D x)^2+16*(T x)^2+4*(Q x)^2) := I.add i₃
  change Integrable (fun x => 4*(D x)^2) at i₁
  change Integrable (fun x => 16*(T x)^2) at i₂
  change Integrable (fun x => 4*(Q x)^2) at i₃
  change Integrable (fun x => 4*(L x)^2) at i₄
  rw [integral_add J i₄,integral_add I i₃,integral_add i₁ i₂] at maj
  simp only [integral_const_mul] at maj
  change (∫ x,(T x)^2)≤(∫ x,(D x)^2)/64+64*(∫ x,(Q x)^2)+4*(∫ x,(L x)^2) at mixed
  have d0 : 0≤∫ x,(D x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  have q0 : 0≤∫ x,(Q x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  have l0 : 0≤∫ x,(L x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  linarith only [maj,mixed,d0,q0,l0]
end KS.Stability