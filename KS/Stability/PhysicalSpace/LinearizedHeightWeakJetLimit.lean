import KS.Stability.PhysicalSpace.LinearizedHeightCutoffLimit
import KS.Stability.PhysicalSpace.LinearizedHeightWeakJet

open Set Filter MeasureTheory
open scoped Topology

namespace KS.Stability

/-- For bounded measurable coefficients, the exact weak polynomial from
the rectangle is dominated by the unsmoothed-in-radius fixed-kernel jet. -/
theorem linearizedHeightWeakJetDensity_cutoff_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → ℝ) (hx : Measurable x) (v : Ω → Fin 3 → ℝ)
    (hv : ∀ j, Measurable (fun ω => v ω j))
    (hv₂ : ∀ j, Integrable (fun ω => (v ω j)^2) μ)
    (b A A₁ m : Ω → ℝ)
    (hb : Measurable b) (hA : Measurable A) (hA₁ : Measurable A₁) (hm : Measurable m)
    {K : ℝ} (_hK : 0 ≤ K)
    (hcoeff : ∀ᵐ ω ∂μ, |b ω| ≤ K ∧ |A ω| ≤ K ∧ |A₁ ω| ≤ K ∧ |m ω| ≤ K) :
    let F := fun ω (j : Fin 3 → ℝ) =>
      linearizedHeightWeakJetDensity (b ω) (A ω) (A₁ ω) (m ω) (j 0) (j 1) (j 2)
    (∀ n : ℕ, Integrable (fun ω => F ω (linearizedHeightCutoffJet (n+1 : ℝ) (x ω) (v ω))) μ) ∧
      Tendsto (fun n : ℕ => ∫ ω, F ω (linearizedHeightCutoffJet (n+1 : ℝ) (x ω) (v ω)) ∂μ)
        atTop (𝓝 (∫ ω, F ω (v ω) ∂μ)) := by
  dsimp only
  obtain ⟨B,hB,hcap⟩ := linearizedHeightCutoffJet_sq_cap
  let D := fun ω => (v ω 0)^2+(v ω 1)^2+(v ω 2)^2
  let J := fun (n : ℕ) ω => linearizedHeightCutoffJet (n+1 : ℝ) (x ω) (v ω)
  let F := fun ω (j : Fin 3 → ℝ) =>
    linearizedHeightWeakJetDensity (b ω) (A ω) (A₁ ω) (m ω) (j 0) (j 1) (j 2)
  have hD : Integrable D μ := ((hv₂ 0).add (hv₂ 1)).add (hv₂ 2)
  let C := Real.exp (2*K)*(2+9*K+4*K^2)*B
  change (∀ n, Integrable (fun ω => F ω (J n ω)) μ) ∧
    Tendsto (fun n => ∫ ω, F ω (J n ω) ∂μ) atTop (𝓝 (∫ ω, F ω (v ω) ∂μ))
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun ω => F ω (J n ω)) μ := by
    have hJ (i : Fin 3) : Measurable (fun ω => J n ω i) :=
      linearizedHeightCutoffJet_measurable x hx v hv _ i
    unfold F linearizedHeightWeakJetDensity
    fun_prop
  have hdom (n : ℕ) : ∀ᵐ ω ∂μ, ‖F ω (J n ω)‖ ≤ C * D ω := by
    filter_upwards [hcoeff] with ω ⟨hbw,haw,hA₁w,hmw⟩
    have hR : 1 ≤ (n : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    let j := J n ω
    have hsq (i : Fin 3) : (j i)^2 ≤ B * D ω := hcap _ _ _ _ hR
    have hab (i k : Fin 3) : |j i| * |j k| ≤ B * D ω := by
      have h := sq_nonneg (|j i|-|j k|)
      rw [sub_sq, sq_abs, sq_abs] at h
      linarith only [h, hsq i, hsq k]
    have hA_sq : (A ω)^2 ≤ K^2 := by
      rw [← sq_abs (A ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) haw 2
    have hE : Real.exp (-2*b ω) ≤ Real.exp (2*K) := by
      apply Real.exp_le_exp.mpr
      linarith [(abs_le.mp hbw).1]
    have hC₁ : |4*A ω| ≤ 4*K := by simpa [abs_mul] using mul_le_mul_of_nonneg_left haw (by norm_num : 0 ≤ (4 : ℝ))
    have hC₂ : |2*A₁ ω-4*(A ω)^2| ≤ 2*K+4*K^2 := by
      apply (abs_sub _ _).trans
      have h₂ : |(2 : ℝ)| = 2 := by norm_num
      have h₄ : |(4 : ℝ)| = 4 := by norm_num
      have hs : |(A ω)^2| = (A ω)^2 := abs_of_nonneg (sq_nonneg _)
      simp only [abs_mul, h₂, h₄, hs]
      linarith only [hA₁w,hA_sq]
    have hC₃ : |2*A ω| ≤ 2*K := by simpa [abs_mul] using mul_le_mul_of_nonneg_left haw (by norm_num : 0 ≤ (2 : ℝ))
    have hterm {q C' : ℝ} (hq : |q| ≤ C') (i k : Fin 3) :
        |q * j i * j k| ≤ C' * (B * D ω) := by
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul hq (hab i k) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        ((abs_nonneg _).trans hq)
    have hchain (a c d e f g : ℝ) :
        |a+c+d+e-f+g| ≤ |a|+|c|+|d|+|e|+|f|+|g| := by
      calc
        _ ≤ |a+c+d+e-f|+|g| := abs_add_le _ _
        _ ≤ (|a+c+d+e|+|f|)+|g| := by gcongr; exact abs_sub (a+c+d+e) f
        _ ≤ ((|a+c+d|+|e|)+|f|)+|g| :=
          by gcongr; exact abs_add_le (a+c+d) e
        _ ≤ (((|a+c|+|d|)+|e|)+|f|)+|g| :=
          by gcongr; exact abs_add_le (a+c) d
        _ ≤ _ := by gcongr; exact abs_add_le a c
    let a := -(j 2)^2
    let c := 4*A ω*j 2*j 1
    let d := (2*A₁ ω-4*(A ω)^2)*j 2*j 0
    let e := (j 1)^2
    let f := 2*A ω*j 1*j 0
    let g := m ω*(j 0)^2
    have ha : |a| ≤ B*D ω := by simpa [a] using hsq 2
    have hc : |c| ≤ (4*K)*(B*D ω) := hterm hC₁ 2 1
    have hd : |d| ≤ (2*K+4*K^2)*(B*D ω) := hterm hC₂ 2 0
    have he : |e| ≤ B*D ω := by simpa [e] using hsq 1
    have hf : |f| ≤ (2*K)*(B*D ω) := hterm hC₃ 1 0
    have hg : |g| ≤ K*(B*D ω) := by
      dsimp only [g]
      rw [pow_two, ← mul_assoc]
      exact hterm hmw 0 0
    have hfin : |a+c+d+e-f+g| ≤ (2+9*K+4*K^2)*(B*D ω) :=
      (hchain a c d e f g).trans (by linarith only [ha,hc,hd,he,hf,hg])
    change ‖Real.exp (-2*b ω)*(a+c+d+e-f+g)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul hE hfin (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    dsimp only [C]
    ring
  have hi := hD.const_mul C
  refine ⟨fun n => hi.mono' (hmeas n) (hdom n), ?_⟩
  apply tendsto_integral_of_dominated_convergence (fun ω => C * D ω) hmeas hi hdom
  filter_upwards with ω
  apply tendsto_const_nhds.congr'
  filter_upwards [linearizedHeightCutoffJet_eventually_eq (x ω) (v ω)] with n hn
  rw [show J n ω = v ω from hn]


end KS.Stability
