import KS.Stability.Estimates.StoppedAmplitude
import KS.Stability.Estimates.LayeredMaterial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped BigOperators

namespace KS.Stability

/-- The full prefix, including its final term, is controlled by a reverse geometric sum. -/
theorem reverseGeometric_sum_range_le (n : ℕ) (s : ℕ → ℝ) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r < 1) (hs : ∀ i ≤ n, 0 ≤ s i)
    (hstep : ∀ i < n, s i ≤ r * s (i + 1)) :
    (∑ i ∈ Finset.range (n + 1), s i) ≤ s n / (1 - r) := by
  have hn : (∑ i ∈ Finset.range (n + 1), s i) * (1 - r) ≤ s n := by
    induction n with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one]
      nlinarith only [mul_nonneg (hs 0 le_rfl) hr₀]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hp := ih (fun i hi => hs i (Nat.le_succ_of_le hi))
        (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
      linarith only [hp, hstep n (Nat.lt_succ_self n)]
  exact (le_div_iff₀ (sub_pos.mpr hr)).2 hn

/-- All amplitudes in an unstopped prefix obey the same threshold as its last layer. -/
theorem scaleAmplitude_prefix_ge {V₀ g m : ℝ} (h₀ : 1 ≤ V₀) (hg : 0 < g ∧ g < 1)
    {n : ℕ} (hn : m ≤ scaleAmplitude V₀ g n) :
    ∀ i ≤ n, m ≤ scaleAmplitude V₀ g i := by
  have hstep (i : ℕ) : scaleAmplitude V₀ g (i + 1) ≤ scaleAmplitude V₀ g i := by
    have hpow : 0 ≤ (1 - g : ℝ) ^ i := pow_nonneg (sub_nonneg.mpr hg.2.le) _
    unfold scaleAmplitude
    rw [pow_succ]
    exact Real.rpow_le_rpow_of_exponent_le h₀ (by nlinarith only [hg.1, hpow])
  exact fun i hi => hn.trans (antitone_nat_of_succ_le hstep hi)

theorem scaleAmplitude_invPower_sum_le (V₀ g m p : ℝ) (h₀ : 1 ≤ V₀)
    (hg : 0 < g ∧ g < 1) (hm : 1 < m) (hp : 0 < p) (n : ℕ)
    (hn : m ≤ scaleAmplitude V₀ g n) :
    (∑ i ∈ Finset.range (n + 1), (scaleAmplitude V₀ g i) ^ (-p)) ≤
      (scaleAmplitude V₀ g n) ^ (-p) / (1 - m ^ (-p * g)) := by
  have hmp : 0 < m := zero_lt_one.trans hm
  have hv := scaleAmplitude_prefix_ge h₀ hg hn
  refine reverseGeometric_sum_range_le n _ (Real.rpow_nonneg hmp.le _)
    (Real.rpow_lt_one_of_one_lt_of_neg hm (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hg.1))
    (fun i hi => Real.rpow_nonneg (hmp.le.trans (hv i hi)) _) ?_
  intro i hi
  rw [scaleAmplitude_succ V₀ g i h₀]
  exact descendingPower_charge_step hm (hv i hi.le) hg.1 hp

/-- The actual ancestor weights have geometric sums with a uniform factor of two. -/
theorem scaleAmplitude_material_sums (V₀ g m a : ℝ) (h₀ : 1 ≤ V₀)
    (hg : 0 < g ∧ g < 1) (hm : 1 < m) (ha : 0 < a) (n : ℕ)
    (hn : m ≤ scaleAmplitude V₀ g n)
    (hrΛ : m ^ (-a * g) ≤ 1 / 2) (hrΘ : m ^ (-(2 / 3 + a) * g) ≤ 1 / 2) :
    let V := scaleAmplitude V₀ g
    let θ := fun i => (V i) ^ (-(2 / 3 + a))
    (∑ i ∈ Finset.range (n + 1), θ i * (V i) ^ (2 / 3 : ℝ)) ≤ 2 * (V n) ^ (-a) ∧
      (∑ i ∈ Finset.range (n + 1), θ i) ≤ 2 * (V n) ^ (-(2 / 3 + a)) := by
  dsimp only
  have hv := scaleAmplitude_prefix_ge h₀ hg hn
  have hpos (i : ℕ) (hi : i ≤ n) : 0 < scaleAmplitude V₀ g i :=
    (zero_lt_one.trans hm).trans_le (hv i hi)
  have hfactor (x r : ℝ) (hx : 0 ≤ x) (hr : r ≤ 1 / 2) : x / (1 - r) ≤ 2 * x := by
    apply (div_le_iff₀ (by linarith)).2
    nlinarith only [mul_nonneg hx (show 0 ≤ 1 - 2 * r by linarith)]
  constructor
  · calc
      _ = ∑ i ∈ Finset.range (n + 1), (scaleAmplitude V₀ g i) ^ (-a) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Real.rpow_add (hpos i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))]
        congr 1
        ring
      _ ≤ _ := (scaleAmplitude_invPower_sum_le V₀ g m a h₀ hg hm ha n hn).trans
        (hfactor _ _ (Real.rpow_nonneg (hpos n le_rfl).le _) hrΛ)
  · exact (scaleAmplitude_invPower_sum_le V₀ g m (2 / 3 + a) h₀ hg hm
      (by linarith) n hn).trans
      (hfactor _ _ (Real.rpow_nonneg (hpos n le_rfl).le _) hrΘ)

/-- The threshold is chosen before the root amplitude, prefix length, and material profile. -/
theorem scaleAmplitude_material_joint_absorption {C C₄ C₂ a g : ℝ}
    (h₄ : 0 ≤ C₄) (h₂ : 0 ≤ C₂) (ha : 0 < a) (hg : 0 < g ∧ g < 1) :
    ∃ m : ℝ, 1 < m ∧
      ∀ (V₀ : ℝ) (n : ℕ) (d : ℕ → ℝ) (k G : ℝ), 1 ≤ V₀ →
      m ≤ scaleAmplitude V₀ g n →
      (∀ i ≤ n, |d i| ≤ C * scaleAmplitude V₀ g i) →
      0 ≤ k → k ≤ (scaleAmplitude V₀ g n) ^ (1 / 3 : ℝ) →
      let V := scaleAmplitude V₀ g
      let θ := fun i => (V i) ^ (-(2 / 3 + a))
      let A := (∑ i ∈ Finset.range (n + 1), θ i * d i) / 2
      let Dmat := ∑ i ∈ Finset.range (n + 1), θ i * d i ^ 2
      (-(Dmat / 4) - G + (C₄ * A ^ 4 + C₂ * k ^ 2 * A ^ 2) ≤ -(Dmat / 8) - G) := by
  let H := 8 * C₄ * C ^ 2 + 8 * C₂
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hε : 0 < 1 / (1 + H) := by positivity
  have htail₀ := (tendsto_rpow_neg_atTop (mul_pos ha hg.1)).eventually_lt_const
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have htail₁ := (tendsto_rpow_neg_atTop (mul_pos (by linarith : 0 < 2 / 3 + a) hg.1)).eventually_lt_const
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have htail₂ := (tendsto_rpow_neg_atTop ha).eventually_lt_const hε
  obtain ⟨l, hl⟩ := Filter.eventually_atTop.1 ((htail₀.and htail₁).and htail₂)
  let m : ℝ := max 2 l
  have hm : 1 < m := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  have hml : l ≤ m := le_max_right _ _
  refine ⟨m, hm, ?_⟩
  intro V₀ n d k G h₀ hn hd hk hkle
  dsimp only
  let V := scaleAmplitude V₀ g
  let θ := fun i => (V i) ^ (-(2 / 3 + a))
  let S := Finset.range (n + 1)
  let Λ := ∑ i ∈ S, θ i * V i ^ (2 / 3 : ℝ)
  let Θ := ∑ i ∈ S, θ i
  let x := (V n) ^ (-a)
  have hpref := scaleAmplitude_prefix_ge h₀ hg hn
  have hV (i : ℕ) (hi : i ∈ S) : 0 ≤ V i :=
    (zero_lt_one.trans hm).le.trans (hpref i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have hθ (i : ℕ) (hi : i ∈ S) : 0 ≤ θ i := Real.rpow_nonneg (hV i hi) _
  have hvn : 0 < V n := (zero_lt_one.trans hm).trans_le hn
  have hx₀ : 0 ≤ x := Real.rpow_nonneg hvn.le _
  have htailm := hl m hml
  have hr₀ : m ^ (-a * g) ≤ 1 / 2 := by simpa only [neg_mul] using htailm.1.1.le
  have hr₁ : m ^ (-(2 / 3 + a) * g) ≤ 1 / 2 := by
    simpa only [neg_mul] using htailm.1.2.le
  have hx : x ≤ 1 / (1 + H) := (hl _ (hml.trans hn)).2.le
  have hx₁ : x ≤ 1 := by
    have hb := (le_div_iff₀ (show 0 < 1 + H by positivity)).1 hx
    nlinarith only [hb, mul_nonneg hx₀ hH]
  have hxH : H * x ≤ 1 := by
    have hb := (le_div_iff₀ (show 0 < 1 + H by positivity)).1 hx
    nlinarith only [hb, hx₀]
  obtain ⟨hΛ, hΘ⟩ := scaleAmplitude_material_sums V₀ g m a h₀ hg hm ha n hn hr₀ hr₁
  have hΛ₀ : 0 ≤ Λ := Finset.sum_nonneg fun i hi =>
    mul_nonneg (hθ i hi) (Real.rpow_nonneg (hV i hi) _)
  have hΛ₃ : Λ ^ 3 ≤ 8 * x := by
    have h_cube : x ^ 3 ≤ x := by
      nlinarith only [mul_nonneg (mul_nonneg hx₀ (show 0 ≤ 1 - x by linarith)) (show 0 ≤ 1 + x by positivity)]
    have h_bound : Λ ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ hΛ₀ hΛ 3
    nlinarith only [h_bound, h_cube]
  have hk₂ : k ^ 2 ≤ (V n) ^ (2 / 3 : ℝ) := by
    have hh := pow_le_pow_left₀ hk hkle 2
    calc
      k ^ 2 ≤ ((V n) ^ (1 / 3 : ℝ)) ^ 2 := hh
      _ = (V n) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hvn.le]
        congr 1
        norm_num
  have hΘk : Θ * k ^ 2 ≤ 2 * x := by
    calc
      Θ * k ^ 2 ≤ (2 * (V n) ^ (-(2 / 3 + a))) * k ^ 2 :=
        mul_le_mul_of_nonneg_right hΘ (sq_nonneg k)
      _ ≤ (2 * (V n) ^ (-(2 / 3 + a))) * (V n) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hk₂ (mul_nonneg (by norm_num) (Real.rpow_nonneg hvn.le _))
      _ = 2 * x := by
        rw [mul_assoc, ← Real.rpow_add hvn]
        congr 2
        ring
  have hbudget : C₄ * C ^ 2 * Λ ^ 3 + 4 * C₂ * Θ * k ^ 2 ≤ 2 := by
    have hL := mul_le_mul_of_nonneg_left hΛ₃ (mul_nonneg h₄ (sq_nonneg C))
    have hT := mul_le_mul_of_nonneg_left hΘk (show 0 ≤ 4 * C₂ by positivity)
    dsimp [H] at hxH
    nlinarith only [hL, hT, hxH]
  exact layeredMaterial_joint_absorption S θ d V hθ hV
    (fun i hi => hd i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) h₄ h₂ hbudget

end KS.Stability
