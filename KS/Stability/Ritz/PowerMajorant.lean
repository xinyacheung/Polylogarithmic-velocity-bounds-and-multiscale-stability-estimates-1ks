import KS.Stability.Ritz.WeightedSeries
open Finset
namespace KS.Stability
noncomputable def ritzWeightedWave (ε : ℝ) (z : ℂ) : ℕ→ℝ
  | 0 => 1
  | n+1 => 4^(n+1)*shockRowMass (shockCoefficients ε z) n
noncomputable def ritzWeightedPower (a : ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0 => fun n=>if n=0 then 1 else 0
  | p+1 => fun n=>∑ k∈range (n+1),a k*ritzWeightedPower a p (n-k)
theorem ritz_wave_weight (ε : ℝ) (z : ℂ)
    (mass : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n) :
    let a:=ritzWeightedWave ε z
    (∀ n,0≤a n) ∧ Summable a ∧ ∑' n,a n≤21 := by
  intro a
  obtain ⟨S,price⟩:=shock_ritz_weighted_series mass
  have H : Summable a := (summable_nat_add_iff 1).mp S
  refine ⟨?_,H,?_⟩
  · intro n;cases n <;> dsimp [a,ritzWeightedWave,shockRowMass] <;> positivity
  · have eq:=H.sum_add_tsum_nat_add 1
    rw [←eq];simpa [a,ritzWeightedWave] using price
theorem ritz_power_weight (a : ℕ→ℝ) (nn : ∀ n,0≤a n) (sa : Summable a)
    (bound : ∑' n,a n≤21) (p : ℕ) :
    let b:=ritzWeightedPower a p
    (∀ n,0≤b n) ∧ Summable b ∧ ∑' n,b n≤21^p := by
  induction p with
  | zero =>
    simp [ritzWeightedPower]
    exact ⟨fun n=>by split <;> norm_num,(hasSum_ite_eq (0:ℕ) (1:ℝ)).summable⟩
  | succ p ih =>
    obtain ⟨N,S,B⟩:=ih
    have H:=hasSum_sum_range_mul_of_summable_norm sa.norm S.norm
    intro b
    change HasSum b ((∑' n,a n)*(∑' n,ritzWeightedPower a p n)) at H
    refine ⟨fun n=>sum_nonneg (fun k _=>mul_nonneg (nn k) (N _)),H.summable,?_⟩
    rw [H.tsum_eq,pow_succ,mul_comm (21^p)]
    exact mul_le_mul bound B (tsum_nonneg N) (by norm_num)

end KS.Stability