import KS.Stability.Ritz.ModeLists
import KS.Stability.ShockProfiles.SeriesSpatialModes
open Finset Complex
namespace KS.Stability
noncomputable def ritzTrueMode (ε : ℝ) (z ζ : ℂ) (n : ℕ) (k : Fin (n+2)) : RitzMode :=
  ⟨shockCoefficients ε z n k*ζ^k.val*(star ζ)^(n+1-k.val),shockMode z n k⟩
noncomputable def ritzTrueLayer (ε : ℝ) (z ζ : ℂ) : ℕ→List RitzMode
  | 0 => [⟨-1,0⟩]
  | n+1 => List.ofFn (ritzTrueMode ε z ζ n)
theorem ritz_true_layer_value (ε : ℝ) (z ζ : ℂ) (n j : ℕ) (x : ℝ) :
    RitzMode.value (ritzTrueLayer ε z ζ (n+1)) x j=shockSpatialLayer ε z ζ j n x := by
  simp only [RitzMode.value,ritzTrueLayer,List.map_ofFn,List.sum_ofFn,Function.comp_def,RitzMode.eval,ritzTrueMode,shockSpatialLayer]
theorem ritz_true_layer_mass (ε : ℝ) (z ζ : ℂ) (n : ℕ) (cap : ‖ζ‖≤1/2) :
    RitzMode.mass (ritzTrueLayer ε z ζ (n+1))≤shockRowMass (shockCoefficients ε z) n := by
  simp only [RitzMode.mass,ritzTrueLayer,List.map_ofFn,List.sum_ofFn,Function.comp_apply,ritzTrueMode,shockRowMass,sum_mul]
  apply sum_le_sum;intro k _
  simp only [norm_mul,norm_pow,norm_star]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [←pow_add,show k.val+(n+1-k.val)=n+1 by have := k.isLt;omega]
  exact pow_le_pow_left₀ (norm_nonneg _) cap _


end KS.Stability
