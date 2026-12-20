import KS.Stability.Ritz.ModePower
open Finset
namespace KS.Stability
theorem ritz_true_power_mass (ε : ℝ) (z ζ : ℂ) (cap : ‖ζ‖≤1/2)
    (bound : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n) (p : ℕ) :
    let l:=ritzTrueLayer ε z ζ
    let a:=fun n=>4^n*RitzMode.mass (RitzMode.powerLayer l p n)
    (∀ n,0≤a n) ∧ Summable a ∧ ∑' n,a n≤21^p := by
  intro l a
  let b:=fun n:ℕ=>(4:ℝ)^n*RitzMode.mass (l n)
  have nn (n : ℕ) : 0≤b n := by
    apply mul_nonneg (by positivity)
    dsimp [RitzMode.mass]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨k,_,rfl⟩:=List.mem_map.mp hx
    positivity
  have le (n : ℕ) : b n≤ritzWeightedWave ε z n := by
    cases n with
    | zero => simp [b,l,ritzTrueLayer,RitzMode.mass,ritzWeightedWave]
    | succ n => exact mul_le_mul_of_nonneg_left (ritz_true_layer_mass ε z ζ n cap) (by positivity)
  have W:=ritz_wave_weight ε z bound
  have S:=Summable.of_nonneg_of_le nn le W.2.1
  have B:=(S.tsum_le_tsum le W.2.1).trans W.2.2
  have E : a=ritzWeightedPower b p := by funext n;exact RitzMode.mass_power l p n
  rw [E]
  exact ritz_power_weight b nn S B p
end KS.Stability
