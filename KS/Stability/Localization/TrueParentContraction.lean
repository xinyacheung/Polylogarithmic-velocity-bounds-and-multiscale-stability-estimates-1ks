import KS.Stability.Localization.TrueGibbsBalances
import KS.Stability.Localization.GibbsUniformHeightBound
import KS.Stability.Localization.QuadraticContactFromJointGibbs
import KS.Stability.Localization.ParentContractionFromContactWithShifts
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace KS.Stability
/-- The lower-contact property on actual protected KS limits, with
the half-receiver increment budget supplied by the actual parent. -/
theorem local_actual_lower_contact_with_shifts : KSActualLimitLowerContactWithShifts := by
  intro φ realφ p epoch x₀ r L σ M mp lp hs sq sn ratio pos U H μ Z mass energy shifts F w height strong
  obtain ⟨D,dp,shift⟩ := shifts
  obtain ⟨O,_,osc⟩ := local_gibbs_uniform_height_bound φ realφ p epoch x₀ r L (-1) 0 pos F height
  let G := fun z : ℝ×ℝ => F (projIcc (-1) 0 (by norm_num) z.1,projIcc (-(1/2):ℝ) (1/2) (by norm_num) z.2)
  have cg : Continuous G := F.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))
  apply local_quadratic_contact_from_joint_gibbs G cg w
  apply local_true_gibbs_balances φ realφ p epoch x₀ r L σ (-1) 0 1 D M O (by norm_num) (by norm_num) zero_le_one dp lp hs sq pos sn ratio mass energy shift osc G w cg.continuousOn _ strong
  intro z hz
  have E := height.tendsto_at ((⟨z.1,hz.1⟩,⟨z.2,hz.2⟩) : Z)
  simpa only [G,projIcc_of_mem _ hz.1,projIcc_of_mem _ hz.2] using E

/-- Uniform local terminal mass contraction at the original parent
scale. The constants are selected before the desired mass and sample. -/
theorem local_true_parent_contraction :
    ∃ C c : ℝ,1≤C ∧ 0<c ∧ c≤1 ∧ ∀ d : ℝ,0<d → d<1 →
      ∃ F η : ℝ,1≤F ∧ 0<η ∧ KSLocalParentContraction C d (c*d^5) F η :=
  local_parent_contraction_from_quadratic_contact_with_shifts local_actual_lower_contact_with_shifts
end KS.Stability