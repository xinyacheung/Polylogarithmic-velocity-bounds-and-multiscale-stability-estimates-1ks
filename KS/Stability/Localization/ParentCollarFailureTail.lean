import KS.Stability.Localization.TerminalFixedSubscaleFees
open Set Filter
open scoped Topology
namespace KS.Stability
/-- Removing a single finite prefix from any original threshold failure
ensures the collar radius and doubled anti-diffusion bounds at all indices. -/
theorem local_parent_collar_failure_tail (B ρ : ℕ→ℝ)
    (large : ∀ n : ℕ,(n:ℝ)≤B n)
    (fee : ∀ n : ℕ,(ρ n)^2*(B n)^(3/4:ℝ)≤1/((n:ℝ)+1)) :
    ∃ sub : ℕ→ℕ,StrictMono sub ∧ (∀ n,Real.exp 1≤B (sub n)) ∧
      (∀ n,(ρ (sub n))^2*(2*B (sub n))^(3/4:ℝ)≤1) ∧
      Tendsto (B ∘ sub) atTop atTop ∧
      Tendsto (fun n => (ρ (sub n))^2*(B (sub n))^(3/4:ℝ)) atTop (𝓝 0) := by
  have Bp (n : ℕ) : 0≤B n := (Nat.cast_nonneg n).trans (large n)
  have D := tendsto_atTop_mono large tendsto_natCast_atTop_atTop
  have zero : Tendsto (fun n => (ρ n)^2*(B n)^(3/4:ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Bp n) _)) fee tendsto_one_div_add_atTop_nhds_zero_nat
  have double : Tendsto (fun n => (ρ n)^2*(2*B n)^(3/4:ℝ)) atTop (𝓝 0) := by
    have H := zero.const_mul ((2:ℝ)^(3/4:ℝ))
    rw [mul_zero] at H
    apply H.congr
    intro n
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Bp n)]
    ring
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((D.eventually_ge_atTop (Real.exp 1)).and (double.eventually_le_const zero_lt_one))
  let sub := fun n : ℕ => N+n
  have sm : StrictMono sub := fun x y h => Nat.add_lt_add_left h N
  refine ⟨sub,sm,fun n => (hN _ (Nat.le_add_right N n)).1,fun n => (hN _ (Nat.le_add_right N n)).2,D.comp sm.tendsto_atTop,zero.comp sm.tendsto_atTop⟩
end KS.Stability
