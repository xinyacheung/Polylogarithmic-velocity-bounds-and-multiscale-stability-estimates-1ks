import KS.Stability.Localization.HyperbolicActualScale
import KS.Stability.Localization.HalfReceiverBurgersLimit
open Filter Set
open scoped Topology
namespace KS.Stability
/-- Uniform failure sequences in the original parent parameters have
the exact vanishing viscosity and anti-diffusion ratio required by the
finite-receiver entropy proof. -/
theorem local_parent_failure_coefficients (B ρ : ℕ → ℝ)
    (bp : ∀ n,0<B n) (large : Tendsto B atTop atTop)
    (fee : Tendsto (fun n => (ρ n)^2*(B n)^(3/4:ℝ)) atTop (𝓝 0)) :
    let r := fun n => ρ n*(B n)^(1/6:ℝ)
    let L := fun n => (B n)^(5/6:ℝ)
    let σ := fun n => (B n)^(-(5/4:ℝ))
    (∀ n,0<L n) ∧ (∀ n,0<σ n) ∧ (∀ n,((L n)^3)⁻¹=(σ n)^2) ∧
      Tendsto σ atTop (𝓝 0) ∧ Tendsto (fun n => ((r n)^2/L n)/σ n) atTop (𝓝 0) ∧
      Tendsto (fun n => (r n)^2/L n) atTop (𝓝 0) := by
  intro r L σ
  have lp (n : ℕ) : 0<L n := Real.rpow_pos_of_pos (bp n) _
  have sp (n : ℕ) : 0<σ n := Real.rpow_pos_of_pos (bp n) _
  have cs (n : ℕ) := local_hyperbolic_actual_scale (ρ:=ρ n) (bp n)
  have sq (n : ℕ) : ((L n)^3)⁻¹=(σ n)^2 := by
    rw [(cs n).2.2.2.1]
    dsimp only [σ]; rw [←Real.rpow_natCast _ 2,←Real.rpow_mul (bp n).le]; norm_num
  have div (n : ℕ) : (r n)^2/L n/σ n=(ρ n)^2*(B n)^(3/4:ℝ) := by
    rw [(cs n).2.2.2.2.1]
    dsimp only [σ]; rw [div_eq_mul_inv,←Real.rpow_neg (bp n).le,mul_assoc,←Real.rpow_add (bp n)]
    norm_num
  have sn : Tendsto σ atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5/4)).comp large
  have rat := fee.congr' (Eventually.of_forall fun n => (div n).symm)
  refine ⟨lp,sp,sq,sn,rat,?_⟩
  have R := rat.mul sn
  simpa only [div_mul_cancel₀ _ (sp _).ne',zero_mul] using R
end KS.Stability
