import KS.Stability.PhysicalSpace.SlopeWholeD3
import KS.Stability.Estimates.InitialSlopeTangentBound
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- Only the primitive bound and the physical background cap are needed
after the fixed initial time. Both include the exact matching time slices. -/
theorem full_tangent_from_primitive (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (R : ℝ≥0) (hR : ‖h1D1 φ‖ ≤ (R:ℝ)) (s a : ℝ≥0) (hs : 0 < s) (k : ℝ) (hk : 1 ≤ k)
    (W B : ℝ) (hW : 24 ≤ W) (hB : 0 ≤ B) :
    let l := slopeNaturalLag k
    let A := a+l
    let T := A+l
    let r := shiftTime (show a+l ≤ A from le_rfl) (initialTime l)
    116*k^4*A.val ≤ W →
    (∀ v ∈ Icc (s:ℝ) ((s:ℝ)+T.val), ∀ x, |physicalKSHeightSlope φ hφ v x| ≤ k^3) →
    (∀ V : H1, ∀ P : C(TimeInterval A,H1), IsPhysicalLinearizedHeight φ hφ s A V P →
      (∃ L R : ℝ, ∀ᵐ x ∂volume, x ∉ Icc L R → h1ToL2 V x=0) →
      ‖h1ToL2 (P r)‖ ≤ B*‖h1ToL2 V‖) →
    ∀ f : realL2Space, ∃ Z : H2,
      h2ToL2 Z = slopeU φ hφ 0 (s+T) f (terminalTime (s+T)) ∧
      h2N2 Z ≤ 2000*k^2*(3*(1+1536*k*W*B)+1)*finiteMildLipschitzConstant s (R+1)*‖f‖ := by
  intro l A T r hw hcap hprim f
  let z := slopeU φ hφ 0 (s+T) f
  have ha : s ≤ s+T := le_add_of_nonneg_right (zero_le : 0 ≤ T)
  have he : s+T ≤ s+T := le_rfl
  let q := shiftTime he (initialTime T)
  let g : realL2Space := ⟨z q,((conservative_operator φ hφ 0 (s+T)).choose_spec f).1 q⟩
  have hq : q=prefixTime ha (terminalTime s) := Subtype.ext (shiftTime_initial_coe he)
  have hp := DFunLike.congr_fun (slopeU_prefix φ hφ 0 ha f) (terminalTime s)
  have hg : ‖g‖ ≤ finiteMildLipschitzConstant s (R+1)*‖f‖ := by
    change ‖z q‖ ≤ _
    rw [hq]
    exact (congrArg norm hp).le.trans (((slopeU φ hφ 0 s f).norm_coe_le_norm _).trans (initial_slope_tangent_bound s R φ hφ hR f))
  have hs' := slopeU_shift φ hφ 0 he f
  change shiftTrajectory he z=slopeU φ hφ (0+s) T g at hs'
  rw [zero_add] at hs'
  obtain ⟨Z,hZ,H⟩ := slope_whole_D3 φ hφ s a hs k hk W B hW hB hw hcap hprim g
  refine ⟨Z,hZ.trans (DFunLike.congr_fun hs' (terminalTime T)).symm,?_⟩
  exact H.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (mul_assoc _ _ _).symm)

end KS.Stability