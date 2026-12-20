import KS.Stability.ShockProfiles.SeriesCharacters
import Mathlib.Data.Fin.Rev
open Complex Finset
namespace KS.Stability
theorem shock_series_reverse_indices {n : ℕ} (k : Fin (n+2)) :
    k.rev.val=n+1-k.val ∧ n+1-k.rev.val=k.val := by
  rw [Fin.val_rev];have := k.isLt;omega
theorem shock_series_reverse_mode (z : ℂ) {n : ℕ} (k : Fin (n+2)) :
    shockMode z n k.rev=star (shockMode z n k) := by
  obtain ⟨a,b⟩:=shock_series_reverse_indices k
  dsimp only [shockMode]
  rw [a] at b ⊢
  simp [b];ring
theorem shock_series_real_coefficients (ε : ℝ) (z : ℂ) (n : ℕ) :
    ∀ k, shockCoefficients ε z n k.rev=star (shockCoefficients ε z n k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    by_cases zero : n=0
    · subst n;rw [shockCoefficients,shockCoefficients];simp
    rw [shockCoefficients,ite_eq_right zero,shockCoefficients,ite_eq_right zero]
    have den : shockDen ε z n k.rev=star (shockDen ε z n k) := by
      simp [shockDen,shock_series_reverse_mode]
    rw [den,Complex.star_def,map_div₀];congr 1
    simp only [map_sum]
    apply sum_congr rfl;intro i _
    conv_lhs => rw [←Equiv.sum_comp Fin.revPerm]
    apply sum_congr rfl;intro s _
    conv_lhs => rw [←Equiv.sum_comp Fin.revPerm]
    apply sum_congr rfl;intro t _
    simp only [Fin.revPerm_apply]
    have same : shockBin i s.rev t.rev=(shockBin i s t).rev := by
      apply Fin.ext
      simp only [shockBin,Fin.val_rev]
      have := i.isLt; have := s.isLt; have := t.isLt;omega
    have H := ih i.val i.isLt s
    have J := ih (n-1-i.val) (by have := i.isLt;omega) t
    rw [same]
    by_cases eqn : shockBin i s t=k
    · rw [ite_eq_left (congrArg Fin.rev eqn),ite_eq_left eqn,H,J];simp
    · rw [ite_eq_right (fun h => eqn (Fin.rev_injective h)),ite_eq_right eqn,map_zero]

theorem shock_series_real_layers (ε : ℝ) (z ζ : ℂ) (j n : ℕ) (x : ℝ) :
    star (shockSpatialLayer ε z ζ j n x)=shockSpatialLayer ε z ζ j n x := by
  rw [shock_series_layer_character,Complex.star_def,map_sum]
  conv_rhs => rw [←Equiv.sum_comp Fin.revPerm]
  apply sum_congr rfl;intro k _
  obtain ⟨a,b⟩ := shock_series_reverse_indices k
  rw [a] at b
  simp only [Fin.revPerm_apply,shock_series_real_coefficients,shock_series_reverse_mode,
    shockCharacter,a,b,map_mul,map_pow,map_neg,←Complex.exp_conj,Complex.star_def,Complex.conj_conj,Complex.conj_ofReal]
  ring


end KS.Stability
