import KS.Stability.Localization.InteractionTimePrice
namespace KS.Stability
/-- Each layer propagates a fixed-center budget for all centers in its
inner set, at the same old times. No measurable center selection is used. -/
theorem local_interaction_shell_center (F : ℝ→ℝ) {c s L P : ℝ} (sp : 0≤s) (lp : 0≤L) (pp : 0≤P) (n : ℕ)
    (outer : ∀ z,|z-c|≤n*s → F z≤L)
    (step : ∀ z,|z-c|+s≤n*s → ∀ H : ℝ,0≤H →
      (∀ y,|y-z|≤s → F y≤H) → F z≤P+H/2) :
    F c≤2*P+L/(2:ℝ)^n := by
  have layers : ∀ i≤n,∀ z,|z-c|+(i:ℝ)*s≤(n:ℝ)*s → F z≤2*P+L/(2:ℝ)^i := by
    intro i
    induction i with
    | zero =>
      intro _ z hz
      simp only [Nat.cast_zero,zero_mul,add_zero] at hz
      have op := outer z hz
      simp only [pow_zero,div_one]; linarith only [op,pp]
    | succ i ih =>
      intro hi z hz
      have eq : ((i+1:ℕ):ℝ)*s=(i:ℝ)*s+s := by push_cast; ring
      rw [eq] at hz
      have is : 0≤(i:ℝ)*s := mul_nonneg (by positivity) sp
      have use := step z (by linarith only [hz,is]) (2*P+L/(2:ℝ)^i) (by positivity) (fun y hy => by
        apply ih (by omega) y
        have tri := abs_add_le (y-z) (z-c)
        rw [show y-z+(z-c)=y-c by ring] at tri
        linarith only [tri,hz,hy])
      rw [pow_succ]
      exact use.trans_eq (by ring)
  apply layers n le_rfl c
  simp
end KS.Stability