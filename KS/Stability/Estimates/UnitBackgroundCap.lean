import KS.Stability.PhysicalSpace.ActualSlopeTangent
import KS.Energy.H2GlobalBound
import KS.Stability.H2FiniteStability
import KS.Stability.PhysicalSpace.FlankSamplingTime
import KS.Stability.PhysicalSpace.SlopeClassicalTime
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability

theorem unit_background_cap :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ≥0) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ),
    ‖h1D1 φ‖ ≤ (R:ℝ) → ∀ t : ℝ, 1 ≤ t → ∀ x : ℝ,
      |physicalKSHeightSlope φ hφ t x| ≤ C*(1+Real.exp (t/4)*(R:ℝ))^2 := by
  let F := Real.exp (1/4:ℝ)+2*Real.exp (1/2:ℝ)
  let D := h2EndpointTimeBound 0 1
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hD : 0 ≤ D := h2EndpointTimeBound_nonneg 0 1
  have hK : 0 ≤ h2RepresentativeConstant0 := norm_nonneg _
  refine ⟨2*h2RepresentativeConstant0*(F+D),by positivity,?_⟩
  intro R φ hφ hR t ht x
  let a : ℝ≥0 := ⟨t-1,sub_nonneg.mpr ht⟩
  let T := a+1
  have he : T.val=t := by change t-1+1=t; ring
  let f := h1D1 φ
  let hf := h1D1_star_fixed φ hφ
  let u := globalRestriction T (globalSolution f hf)
  let hw : a+1 ≤ T := le_rfl
  let v := shiftTrajectory hw u
  let g := u (shiftTime hw (initialTime 1))
  let M := Real.exp (t/4)*(R:ℝ)
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le R.property
  have hum : ‖u‖ ≤ M := by
    have H := norm_globalRestriction_globalSolution_le_exp f hf T
    have ee : (1/4:ℝ)*(T:ℝ)=t/4 := by change (1/4:ℝ)*T.val=t/4; rw [he]; ring
    have H' : ‖u‖ ≤ Real.exp (t/4)*‖f‖ := H.trans_eq (congrArg (fun r : ℝ => Real.exp r * ‖f‖) ee)
    exact H'.trans (mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le)
  have hg : ‖g‖ ≤ M := (u.norm_coe_le_norm _).trans hum
  have hv : ‖v‖ ≤ M := (ContinuousMap.norm_le v hM).mpr (fun r => (u.norm_coe_le_norm _).trans hum)
  let y := terminalTime (1:ℝ≥0)
  let A := evolutionL2ToH2 0 1 zero_lt_one g
  let B := duhamelH2 0 1 v v y
  let Z := A-B
  have hu := (globalSolution_isWeightedMildSolution f hf T).shift_zero hw f u
  have hfix := DFunLike.congr_fun ((isWeightedMildSolution_iff ..).mp hu) y
  have hZ : h2ToL2 Z = v y := by
    rw [show h2ToL2 Z=h2ToL2 A-h2ToL2 B from map_sub ..,h2ToL2_evolutionL2ToH2,h2ToL2_duhamelH2]
    exact hfix
  have ha : h2N2 A ≤ F*‖g‖ := by simpa [A,F] using h2N2_evolutionL2ToH2_le 0 1 zero_lt_one g
  have hb : h2N2 B ≤ D*(M*M) := (h2N2_duhamelH2_le_on 0 1 v v y).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hv hv (norm_nonneg _) hM) hD)
  have hz : h2N2 Z ≤ (F+D)*(1+M)^2 := by
    refine (h2N2_sub_le A B).trans ((add_le_add (ha.trans (mul_le_mul_of_nonneg_left hg hF)) hb).trans ?_)
    nlinarith only [mul_nonneg hF hM,mul_nonneg hD hM,mul_nonneg hF (sq_nonneg M),hF,hD]
  have hzt : h2ToL2 Z=h1D1 (globalHeightTimeExtend φ hφ t) := by
    rw [globalHeightTimeExtend_of_nonneg φ hφ t (by linarith)]
    let τ : ℝ≥0 := ⟨t,by linarith⟩
    change h2ToL2 Z = h1D1 (globalHeight φ hφ τ)
    rw [globalHeight_slope,hZ]
    change globalSolution f hf (a+1) = globalSolution f hf _
    congr 1; exact Subtype.ext he
  have hcont := (physicalKSHeightSlope_lipschitz φ hφ (show 0<t by linarith)).choose_spec.continuous
  have hid : physicalKSHeightSlope φ hφ t = fun w => 2*((h2Representative0 Z) w).re := by
    apply hcont.ae_eq_iff_eq (μ := volume) (continuous_const.mul (Complex.continuous_re.comp (h2Representative0 Z).continuous)) |>.mp
    have hae := h2Representative0_ae Z
    rw [hzt] at hae
    filter_upwards [hae,physicalKSHeightSlope_eq_twice_global_ae φ hφ (show 0<t by linarith)] with w hw hp
    change physicalKSHeightSlope φ hφ t w = 2*((h2Representative0 Z) w).re
    rw [hw]; exact hp.1
  rw [hid]
  calc
    |2*((h2Representative0 Z) x).re| ≤ 2*‖(h2Representative0 Z) x‖ := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2*(h2RepresentativeConstant0*((F+D)*(1+M)^2)) := by
      exact mul_le_mul_of_nonneg_left (((h2Representative0 Z).norm_coe_le_norm x).trans
        ((norm_h2Representative0_le Z).trans (mul_le_mul_of_nonneg_left ((norm_le_h2N2 Z).trans hz) hK))) (by norm_num)
    _ = _ := by dsimp [M]; ring

end KS.Stability