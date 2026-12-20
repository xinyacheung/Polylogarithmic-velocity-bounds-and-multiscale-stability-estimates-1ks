import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KS.Stability

theorem descendingPower_charge_step {m V g ε : ℝ}
    (hm : 1 < m) (hV : m ≤ V) (hg : 0 < g) (hε : 0 < ε) :
    V ^ (-ε) ≤ m ^ (-ε * g) * (V ^ (1 - g)) ^ (-ε) := by
  calc
    V ^ (-ε) = V ^ (-ε * g) * (V ^ (1 - g)) ^ (-ε) := by
      rw [← Real.rpow_mul (by linarith : 0 ≤ V),
        ← Real.rpow_add (by linarith : 0 < V)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by linarith) hV (by nlinarith))
      (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)


/-- A finite child-rate chain with unit inheritance coefficient and a reverse geometric charge. -/
theorem rateChain_le_of_geometric_charge (n : ℕ) (B s : ℕ → ℝ)
    {r K : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hK : 0 ≤ K) (hs₀ : 0 ≤ s 0)
    (hs : ∀ i < n, s i ≤ r * s (i + 1))
    (hB : ∀ i < n, B i ≤ B (i + 1) + K * s i) :
    B 0 ≤ B n + K * r * s n / (1 - r) := by
  have hstep : ∀ i < n,
      (1 - r) * B i + K * r * s i ≤ (1 - r) * B (i + 1) + K * r * s (i + 1) := by
    intro i hi
    nlinarith only [mul_le_mul_of_nonneg_left (hB i hi) (sub_nonneg.mpr hr₁.le),
      mul_le_mul_of_nonneg_left (hs i hi) hK]
  have hchain : ∀ j ≤ n,
      (1 - r) * B 0 + K * r * s 0 ≤ (1 - r) * B j + K * r * s j := by
    intro j
    induction j with
    | zero => exact fun _ => le_rfl
    | succ j ih =>
        exact fun hj =>
          (ih (Nat.le_trans (Nat.le_succ j) hj)).trans (hstep j (Nat.lt_of_succ_le hj))
  have hnum : (B 0 - B n) * (1 - r) ≤ K * r * s n := by
    nlinarith only [hchain n le_rfl, mul_nonneg (mul_nonneg hK hr₀) hs₀]
  linarith only [(le_div_iff₀ (sub_pos.mpr hr₁)).2 hnum]


/-- The v2 amplitude recursion has a uniform additive charge; the final rate has coefficient one. -/
theorem stopped_scale_rate_chain_bound (n : ℕ) (V B : ℕ → ℝ)
    {m g ε K : ℝ} (hm : 1 < m) (hg : 0 < g ∧ g < 1)
    (hε : 0 < ε) (hK : 0 ≤ K)
    (hV : ∀ i ≤ n, m ≤ V i)
    (hnext : ∀ i < n, V (i + 1) = V i ^ (1 - g))
    (hB : ∀ i < n, B i ≤ B (i + 1) + K * V i ^ (-ε)) :
    B 0 ≤ B n + K * m ^ (-ε * g) * m ^ (-ε) / (1 - m ^ (-ε * g)) := by
  let r : ℝ := m ^ (-ε * g)
  let s : ℕ → ℝ := fun i => V i ^ (-ε)
  have hm₀ : 0 < m := zero_lt_one.trans hm
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hm₀.le _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hm
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hε) hg.1)
  have hs₀ : 0 ≤ s 0 :=
    Real.rpow_nonneg (hm₀.le.trans (hV 0 (Nat.zero_le n))) _
  have hs : ∀ i < n, s i ≤ r * s (i + 1) := by
    intro i hi
    change V i ^ (-ε) ≤ r * V (i + 1) ^ (-ε)
    rw [hnext i hi]
    exact descendingPower_charge_step hm (hV i hi.le) hg.1 hε
  have hsEnd : s n ≤ m ^ (-ε) :=
    Real.rpow_le_rpow_of_nonpos hm₀ (hV n le_rfl) (neg_nonpos.mpr hε.le)
  calc
    B 0 ≤ B n + K * r * s n / (1 - r) :=
      rateChain_le_of_geometric_charge n B s hr₀ hr₁ hK hs₀ hs hB
    _ ≤ B n + K * r * m ^ (-ε) / (1 - r) := by
      exact add_le_add_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsEnd (mul_nonneg hK hr₀))
          (sub_nonneg.mpr hr₁.le)) (B n)



/-- The last child may be below the stopping threshold. Every charged mother is still above it. -/
theorem stopped_scale_rate_chain_bound_first_stop (n : ℕ) (V B : ℕ → ℝ)
    {m g ε K : ℝ} (hm : 1 < m) (hg : 0 < g ∧ g < 1)
    (hε : 0 < ε) (hK : 0 ≤ K)
    (hV : ∀ i < n, m ≤ V i)
    (hnext : ∀ i < n, V (i + 1) = V i ^ (1 - g))
    (hB : ∀ i < n, B i ≤ B (i + 1) + K * V i ^ (-ε)) :
    B 0 ≤ B n + K * m ^ (-ε) / (1 - m ^ (-ε * g)) := by
  let r : ℝ := m ^ (-ε * g)
  let q : ℝ := m ^ (-ε)
  have hq : 0 ≤ q := Real.rpow_nonneg (zero_lt_one.trans hm).le _
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hm
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hε) hg.1)
  have hd : 0 < 1 - r := sub_pos.mpr hr
  change B 0 ≤ B n + K * q / (1 - r)
  cases n with
  | zero => exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hK hq) hd.le)
  | succ j =>
    have hhead : B 0 ≤ B j + K * r * q / (1 - r) :=
      stopped_scale_rate_chain_bound j V B hm hg hε hK
        (fun i hi => hV i (Nat.lt_succ_of_le hi))
        (fun i hi => hnext i (Nat.lt_trans hi (Nat.lt_succ_self j)))
        (fun i hi => hB i (Nat.lt_trans hi (Nat.lt_succ_self j)))
    have hcost : V j ^ (-ε) ≤ q :=
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hm)
        (hV j (Nat.lt_succ_self j)) (neg_nonpos.mpr hε.le)
    have hlast : B j ≤ B (j + 1) + K * q := by
      exact (hB j (Nat.lt_succ_self j)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hcost hK) (B (j + 1)))
    have hsum : K * r * q / (1 - r) + K * q = K * q / (1 - r) := by
      field_simp [ne_of_gt hd]
      ring
    linarith only [hhead, hlast, hsum]

/-- Consumption of the three v2 mother charges: fixed window cost, child gauge end cost,
and the child remainder at the mother crude rate. -/
theorem stopped_scale_parent_cost_chain_bound_first_stop (n : ℕ) (V B : ℕ → ℝ)
    {m g D κ a K : ℝ} (hm : 1 < m) (hg : 0 < g ∧ g < 1)
    (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hK : 0 ≤ K) (hbudget : 4 + κ < D * g)
    (hV : ∀ i < n, m ≤ V i)
    (hnext : ∀ i < n, V (i + 1) = V i ^ (1 - g))
    (hB : ∀ i < n, B i ≤ B (i + 1) + K *
      (V i ^ (-(D - κ)) +
       V i ^ (-(g * D - κ - (1 - g) * (4 / 3 - a))) +
       V i ^ (-(g * (D - κ) - 4 / 3)))) :
    let ε := min (D - κ)
      (min (g * D - κ - (1 - g) * (4 / 3 - a)) (g * (D - κ) - 4 / 3))
    B 0 ≤ B n + (3 * K) * m ^ (-ε) / (1 - m ^ (-ε * g)) := by
  let d₀ := D - κ
  let d₁ := g * D - κ - (1 - g) * (4 / 3 - a)
  let d₂ := g * (D - κ) - 4 / 3
  let ε := min d₀ (min d₁ d₂)
  have hg₁ : 0 < 1 - g := sub_pos.mpr hg.2
  have hD : 0 < D := by
    by_contra h
    linarith only [hbudget, hκ, mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hg.1.le]
  have hd₀ : 0 < d₀ := by
    dsimp [d₀]
    nlinarith only [hbudget, mul_pos hD hg₁]
  have hd₁ : 0 < d₁ := by
    dsimp [d₁]
    nlinarith only [hbudget, hg.1, mul_nonneg hg₁.le ha]
  have hd₂ : 0 < d₂ := by
    dsimp [d₂]
    nlinarith only [hbudget, mul_nonneg hg₁.le hκ]
  have hε : 0 < ε := lt_min hd₀ (lt_min hd₁ hd₂)
  have hε₀ : ε ≤ d₀ := min_le_left _ _
  have hε₁ : ε ≤ d₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₂ : ε ≤ d₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hcharges : ∀ i < n, B i ≤ B (i + 1) + (3 * K) * V i ^ (-ε) := by
    intro i hi
    have hv : 1 ≤ V i := hm.le.trans (hV i hi)
    have hf₀ := Real.rpow_le_rpow_of_exponent_le hv (neg_le_neg hε₀)
    have hf₁ := Real.rpow_le_rpow_of_exponent_le hv (neg_le_neg hε₁)
    have hf₂ := Real.rpow_le_rpow_of_exponent_le hv (neg_le_neg hε₂)
    have hlocal : B i ≤ B (i + 1) + K *
        (V i ^ (-d₀) + V i ^ (-d₁) + V i ^ (-d₂)) := hB i hi
    nlinarith only [hlocal, mul_le_mul_of_nonneg_left (add_le_add (add_le_add hf₀ hf₁) hf₂) hK]
  exact stopped_scale_rate_chain_bound_first_stop n V B hm hg hε (mul_nonneg (by norm_num) hK)
    hV hnext hcharges

end KS.Stability
