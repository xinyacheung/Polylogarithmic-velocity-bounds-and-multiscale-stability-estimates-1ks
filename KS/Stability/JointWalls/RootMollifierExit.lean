import KS.Stability.JointWalls.RootBoxEndpoint
import KS.Stability.PhysicalSpace.WindowMass
import KS.Stability.PhysicalSpace.LinearizedHeightUnmollifiedTrace
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Removing the real spatial mollifier at each endpoint recovers the
complex L² norm of the actual real KS height, with no derivative loss. -/
theorem IsPhysicalLinearizedHeight.root_mollifier_exit (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0<s) (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (t : TimeInterval T) :
    let ε := fun n : ℕ=>((n:ℝ)+1)⁻¹
    let ρ := fun n=>physicalLinearizedHeightMollifier (ε n) (by dsimp [ε];positivity)
    let V := fun n=>linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel (ρ n)) ((s:ℝ)+t.val)
    Tendsto (fun n=>Real.sqrt (∫ x,(V n x)^2)) atTop (𝓝 ‖h1ToL2 (P t)‖) := by
  intro ε ρ V
  have E := hP.mollified_energy_trace_tendsto φ hφ s T hs P₀ P t (h:=1) (θ:=0) zero_lt_one
  simp only [physicalKSHeightWeight,zero_div,zero_mul,neg_zero,Real.exp_zero,one_mul] at E
  rw [real_mass (P t) (hP.2.1 t)] at E
  have cancel (x : ℝ) : 2*(x/2)=x := by ring
  have X := (E.const_mul 2).sqrt
  simpa only [integral_div,cancel,Real.sqrt_sq (norm_nonneg _),Function.comp_def] using X

/-- An iterated cutoff/mollifier estimate passes to true physical endpoint
norms. Cost that may grow with the mollifier goes to zero first at fixed
kernel; only the second error price is uniform in the kernel. -/
theorem joint_wall_root_iterated_limit (p q : ℕ → ℕ → ℝ) (P Q : ℕ → ℝ) (x y K B : ℝ)
    (D : ℕ → ℝ) (hp : ∀ i,Tendsto (p i) atTop (𝓝 (P i))) (hq : ∀ i,Tendsto (q i) atTop (𝓝 (Q i)))
    (hx : Tendsto P atTop (𝓝 x)) (hy : Tendsto Q atTop (𝓝 y))
    (window : ∀ i,∀ᶠ j : ℕ in atTop,q i j≤K*p i j+D i*((j:ℝ)+1)⁻¹+B*((i:ℝ)+1)⁻¹) : y≤K*x := by
  have small : Tendsto (fun n : ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have cut (i : ℕ) : Q i≤K*P i+B*((i:ℝ)+1)⁻¹ := by
    have H := le_of_tendsto_of_tendsto (hq i)
      ((((hp i).const_mul K).add (small.const_mul (D i))).add_const (B*((i:ℝ)+1)⁻¹)) (window i)
    simpa only [mul_zero,add_zero] using H
  have endLimit := le_of_tendsto_of_tendsto' hy ((hx.const_mul K).add (small.const_mul B)) cut
  simpa only [mul_zero,add_zero] using endLimit
end KS.Stability