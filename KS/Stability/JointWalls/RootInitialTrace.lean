import KS.Stability.Estimates.UniformLongTangent
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Removing the positive initial cutoff costs no factor. The terminal
price is kept fixed as the starting elapsed time tends to zero. -/
theorem joint_wall_root_initial_trace (R : ℝ≥0) (B β : ℝ) (hB : 1≤B)
    (tail : ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ),‖h1D1 φ‖≤(R:ℝ) →
      ∀ (A : ℝ≥0) (r δ : TimeInterval A) (V : H1) (P : C(TimeInterval A,H1)),
        IsPhysicalLinearizedHeight φ hφ 2 A V P →
        (∃ L M : ℝ,∀ᵐ x ∂volume,x∉Icc L M → h1ToL2 V x=0) → 0<δ.val → δ.val≤r.val → δ.val≤1 →
        ‖h1ToL2 (P r)‖≤B*Real.exp (β*r.val)*‖h1ToL2 (P δ)‖) : PrimitiveRate R B β := by
  intro φ hφ rad A r V P sol support
  by_cases hr : r.val=0
  · have zero : r=initialTime A := Subtype.ext hr
    rw [zero,show (initialTime A).val=0 by rfl,sol.1,mul_zero,Real.exp_zero,mul_one]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hB (norm_nonneg (h1ToL2 V))
  have pos := lt_of_le_of_ne r.property.1 (Ne.symm hr)
  let e := min r.val 1
  have ep : 0<e := lt_min pos zero_lt_one
  let d := fun n : ℕ=>e/((n:ℝ)+1)
  have dp (n : ℕ) : 0<d n := div_pos ep (by positivity)
  have small (n : ℕ) : d n≤e := div_le_self ep.le (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have upper (n : ℕ) : d n≤r.val := (small n).trans (min_le_left _ _)
  let δ := fun n : ℕ=>(⟨d n,(dp n).le,(upper n).trans r.property.2⟩ : TimeInterval A)
  have lim : Tendsto d atTop (𝓝 0) := by
    have I : Tendsto (fun n : ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [d,div_eq_mul_inv,mul_zero] using I.const_mul e
  have td : Tendsto δ atTop (𝓝 (initialTime A)) := tendsto_subtype_rng.mpr lim
  have fin := (h1ToL2.continuous.comp P.continuous).norm.continuousAt.tendsto.comp td
  have H := le_of_tendsto_of_tendsto' tendsto_const_nhds (fin.const_mul (B*Real.exp (β*r.val)))
    (fun n=>tail φ hφ rad A r (δ n) V P sol support (dp n) (upper n) ((small n).trans (min_le_right _ _)))
  simpa only [Function.comp_apply,sol.1] using H
end KS.Stability