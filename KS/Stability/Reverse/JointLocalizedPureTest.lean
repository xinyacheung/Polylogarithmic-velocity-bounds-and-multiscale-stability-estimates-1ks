import KS.Stability.Reverse.JointFlankCanonicalRegularity
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- An IMS cutoff of the actual H² clamped field is a legitimate
whole-cell weak test. Endpoint traces vanish either at a physical wall
or at a clamped end of the cutoff. -/
theorem reverse_joint_localized_pure_test (Y χ : ℝ → ℝ) (l u : ℝ)
    (hy : ContDiff ℝ 1 Y) (ac : AbsolutelyContinuousOnInterval (deriv Y) l u)
    (d₂ : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x)
    (i₀ : MemLp Y 2 volume) (i₁ : MemLp (deriv Y) 2 volume) (i₂ : MemLp (deriv (deriv Y)) 2 volume)
    (c : ContDiff ℝ 2 χ) (compact : HasCompactSupport χ) :
    let V := fun x => χ x*Y x
    ContDiff ℝ 1 V ∧ AbsolutelyContinuousOnInterval (deriv V) l u ∧
      (∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv V) x) ∧ MemLp (deriv (deriv V)) 2 volume ∧
      ∀ x,(Y x=0 ∧ deriv Y x=0) ∨ (χ x=0 ∧ deriv χ x=0) → V x=0 ∧ deriv V x=0 := by
  intro V
  have dχ := c.differentiable (by decide)
  have dy := hy.differentiable (by decide)
  have c₁ : ContDiff ℝ 1 (deriv χ) := c.deriv'
  have dV : deriv V=fun x => deriv χ x*Y x+χ x*deriv Y x :=
    funext fun x => ((dχ x).hasDerivAt.mul (dy x).hasDerivAt).deriv
  have E : ∀ᵐ x ∂volume,HasDerivAt (deriv V)
      (deriv (deriv χ) x*Y x+deriv χ x*deriv Y x+(deriv χ x*deriv Y x+χ x*deriv (deriv Y) x)) x := by
    filter_upwards [d₂] with x hx
    rw [dV]
    exact (((c.differentiable_deriv_two x).hasDerivAt.mul (dy x).hasDerivAt).add
      ((dχ x).hasDerivAt.mul hx.hasDerivAt))
  have b₀ := c.continuous.memLp_top_of_hasCompactSupport compact volume
  have b₁ := c₁.continuous.memLp_top_of_hasCompactSupport compact.deriv volume
  have b₂ := c₁.continuous_deriv_one.memLp_top_of_hasCompactSupport compact.deriv.deriv volume
  have I : MemLp (fun x => deriv (deriv χ) x*Y x+deriv χ x*deriv Y x+
      (deriv χ x*deriv Y x+χ x*deriv (deriv Y) x)) 2 volume :=
    ((b₂.mul i₀).add (b₁.mul i₁)).add ((b₁.mul i₁).add (b₀.mul i₂))
  refine ⟨(c.of_le (by decide)).mul hy,?_,E.mono (fun x hx => hx.differentiableAt),
    I.ae_eq (E.mono (fun x hx => hx.deriv.symm)),?_⟩
  · rw [dV]
    exact (c₁.contDiffOn.absolutelyContinuousOnInterval.mul hy.contDiffOn.absolutelyContinuousOnInterval).add
      ((c.of_le (show (1 : ℕ∞ω)≤2 by decide)).contDiffOn.absolutelyContinuousOnInterval.mul ac)
  · intro x hout
    rcases hout with ⟨v,d⟩|⟨v,d⟩ <;> simp [V,dV,v,d]

end KS.Stability

