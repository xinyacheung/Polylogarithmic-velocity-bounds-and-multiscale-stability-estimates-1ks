import KS.Stability.Reverse.JointIMSIntegralOneSided
import KS.Stability.Estimates.ReferencePhysicalScales
open Filter
namespace KS.Stability

/-- At the actual cell width W=V^(-1/3+d), the full one-sided IMS
loss uses one half of the 1/128 deep-cell rate, uniformly in the level. -/
theorem reverse_joint_ims_scale_payment {α κ d C ε : ℝ} (cp : 0≤C) (ep : 0<ε)
    (gap : α+2*κ<4*d) :
    ∃ m : ℝ,1≤m ∧ ∀ V≥m,∀ s₂ s₄ : ℝ,
      let W := V^(-1/3+d)
      0≤s₂ → s₂≤C*(W⁻¹)^2 → s₄≤C*(W⁻¹)^4 →
      2*s₄+25*s₂^2/ε+4*ε*s₂^2≤(V^(4/3-α-2*κ)/128)/2 := by
  let A := 2*C+25*C^2/ε+4*ε*C^2
  have ap : 0≤A := by dsimp only [A];positivity
  let b := 4*d-α-2*κ
  have bp : 0<b := by dsimp only [b];linarith
  obtain ⟨m,cut⟩ := eventually_atTop.1 ((tendsto_rpow_neg_atTop bp).eventually_lt_const (by positivity : 0<1/(256*(A+1))))
  refine ⟨max 1 m,le_max_left _ _,?_⟩
  intro V hV s₂ s₄ W pp cap₂ cap₄
  have vp := zero_lt_one.trans_le ((le_max_left 1 m).trans hV)
  have wp : 0<W := Real.rpow_pos_of_pos vp _
  have small := cut V ((le_max_right _ _).trans hV)
  have h := (lt_div_iff₀ (by positivity : 0<256*(A+1))).mp small
  have prod : V^(-b)*V^(4/3-α-2*κ)=(W⁻¹)^4 := by
    dsimp only [W];rw [←Real.rpow_neg vp.le,←Real.rpow_mul_natCast vp.le,←Real.rpow_add vp];congr 1;dsimp only [b];norm_num; ring
  have out := mul_le_mul_of_nonneg_right h.le (Real.rpow_nonneg vp.le (4/3-α-2*κ))
  have p := mul_nonneg (Real.rpow_nonneg vp.le (-b)) (Real.rpow_nonneg vp.le (4/3-α-2*κ))
  have bound : A*(W⁻¹)^4≤(V^(4/3-α-2*κ)/128)/2 := by rw [←prod];linarith only [out,p]
  have z := pow_le_pow_left₀ pp cap₂ 2
  rw [mul_pow,←pow_mul] at z
  norm_num only [Nat.reduceMul] at z
  apply le_trans _ bound
  dsimp only [A]
  calc
    _ ≤ 2*(C*(W⁻¹)^4)+25*(C^2*(W⁻¹)^4)/ε+4*ε*(C^2*(W⁻¹)^4) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left cap₄ (by norm_num)) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z (by norm_num)) ep.le))
        (mul_le_mul_of_nonneg_left z (by positivity))
    _ = _ := by ring
end KS.Stability


