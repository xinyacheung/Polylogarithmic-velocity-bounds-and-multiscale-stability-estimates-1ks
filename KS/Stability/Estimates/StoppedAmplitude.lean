import KS.Stability.Estimates.RateRecursion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find

namespace KS.Stability

/-- The explicit trajectory for repeated real-power amplitude reduction. -/
noncomputable def scaleAmplitude (V₀ g : ℝ) (i : ℕ) : ℝ :=
  V₀ ^ ((1 - g) ^ i)

theorem scaleAmplitude_zero (V₀ g : ℝ) : scaleAmplitude V₀ g 0 = V₀ := by
  simp [scaleAmplitude]

theorem scaleAmplitude_succ (V₀ g : ℝ) (i : ℕ) (h₀ : 1 ≤ V₀) :
    scaleAmplitude V₀ g (i + 1) = (scaleAmplitude V₀ g i) ^ (1 - g) := by
  unfold scaleAmplitude
  rw [pow_succ, Real.rpow_mul (zero_le_one.trans h₀)]

/-- The minimum index below the threshold exists even when the initial amplitude is below it. -/
theorem scaleAmplitude_first_stop {V₀ m g : ℝ} (h₀ : 1 ≤ V₀)
    (hm : 1 < m) (hg : 0 < g ∧ g < 1) :
    ∃ n : ℕ, scaleAmplitude V₀ g n < m ∧ ∀ i < n, m ≤ scaleAmplitude V₀ g i := by
  classical
  have hpow : Filter.Tendsto (fun i : ℕ => (1 - g) ^ i) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hg.2.le)
      (sub_lt_self 1 hg.1)
  have hcont := Real.continuous_const_rpow (ne_of_gt (zero_lt_one.trans_le h₀))
  have hlim : Filter.Tendsto (scaleAmplitude V₀ g) Filter.atTop (nhds (1 : ℝ)) := by
    change Filter.Tendsto (fun i : ℕ => V₀ ^ ((1 - g) ^ i)) Filter.atTop (nhds (1 : ℝ))
    simpa only [Function.comp_def, Real.rpow_zero] using
      (hcont.tendsto (0 : ℝ)).comp hpow
  have hex : ∃ n : ℕ, scaleAmplitude V₀ g n < m := (hlim.eventually_lt_const hm).exists
  exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => le_of_not_gt (Nat.find_min hex hi)⟩

theorem scaleAmplitude_zero_first_stop {V₀ m g : ℝ} {n : ℕ}
    (h₀ : V₀ < m) (hbefore : ∀ i < n, m ≤ scaleAmplitude V₀ g i) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
      have h : m ≤ V₀ := by
        simpa only [scaleAmplitude_zero] using (hbefore 0 (Nat.zero_lt_succ n))
      exact (not_le_of_gt h₀ h).elim

/-- The explicit amplitude trajectory consumes the three mother charges up to its own first stop. -/
theorem stopped_scale_rate_bound_of_stopped_amplitude (B : ℕ → ℝ)
    {V₀ m g D κ a K Bstar : ℝ} (h₀ : 1 ≤ V₀) (hm : 1 < m) (hg : 0 < g ∧ g < 1)
    (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hK : 0 ≤ K) (hbudget : 4 + κ < D * g)
    (hstep : ∀ i, m ≤ scaleAmplitude V₀ g i → B i ≤ B (i + 1) + K *
      ((scaleAmplitude V₀ g i) ^ (-(D - κ)) +
       (scaleAmplitude V₀ g i) ^ (-(g * D - κ - (1 - g) * (4 / 3 - a))) +
       (scaleAmplitude V₀ g i) ^ (-(g * (D - κ) - 4 / 3))))
    (hstop : ∀ i, scaleAmplitude V₀ g i < m → B i ≤ Bstar) :
    let ε := min (D - κ)
      (min (g * D - κ - (1 - g) * (4 / 3 - a)) (g * (D - κ) - 4 / 3))
    B 0 ≤ Bstar + (3 * K) * m ^ (-ε) / (1 - m ^ (-ε * g)) := by
  obtain ⟨n, hn, hbefore⟩ := scaleAmplitude_first_stop h₀ hm hg
  dsimp only
  exact (stopped_scale_parent_cost_chain_bound_first_stop n (scaleAmplitude V₀ g) B
    hm hg hκ ha hK hbudget hbefore (fun i _ => scaleAmplitude_succ V₀ g i h₀)
    (fun i hi => hstep i (hbefore i hi))).trans (add_le_add_left (hstop n hn) _)

end KS.Stability
