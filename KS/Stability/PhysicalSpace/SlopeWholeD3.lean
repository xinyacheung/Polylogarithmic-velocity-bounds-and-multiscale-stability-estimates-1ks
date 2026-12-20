import KS.Stability.PhysicalSpace.SlopeWholeD2
import KS.Stability.PhysicalSpace.SlopeNaturalH2
import KS.Stability.Estimates.ConservativeOperatorRestart
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability

theorem slope_whole_D3 (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s a : ℝ≥0) (hs : 0 < s) (k : ℝ) (hk : 1 ≤ k) (W B : ℝ) (hW : 24 ≤ W) (hB : 0 ≤ B) :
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
      h2ToL2 Z = slopeU φ hφ s T f (terminalTime T) ∧
      h2N2 Z ≤ 2000*k^2*(3*(1+1536*k*W*B)+1)*‖f‖ := by
  intro l A T r hw hcap hprim f
  have ha : A ≤ T := le_add_of_nonneg_right (show 0 ≤ l from bot_le)
  have hab : A+l ≤ T := le_rfl
  let z := slopeU φ hφ s T f
  let q := shiftTime hab (initialTime l)
  let g : realL2Space := ⟨z q,((conservative_operator φ hφ s T).choose_spec f).1 q⟩
  have hp := slopeU_prefix φ hφ s ha f
  have he : z q = slopeU φ hφ s A f (terminalTime A) := by
    have H := DFunLike.congr_fun hp (terminalTime A)
    convert H using 1
    change z q = z _
    congr 1
    apply Subtype.ext
    change A.val+0=A.val
    ring
  have hD := slope_whole_D2 φ hφ s a hs k hk W B hW hB hw
    (fun v hv => hcap v ⟨hv.1,hv.2.trans (add_le_add le_rfl (show A.val ≤ T.val from ha))⟩) hprim f
  have hg : ‖g‖ ≤ (3*(1+1536*k*W*B)+1)*‖f‖ := by change ‖z q‖ ≤ _; rwa [he]
  have hshift := slopeU_shift φ hφ s hab f
  obtain ⟨Z,hZ,H⟩ := slope_natural_H2 φ hφ (s+A) (add_pos_of_pos_of_nonneg hs (show 0 ≤ A from bot_le)) k hk g (by
    intro v hv
    apply hcap
    exact ⟨(le_add_of_nonneg_right A.property).trans hv.1,hv.2.trans_eq (add_assoc (s:ℝ) A.val l.val)⟩)
  refine ⟨Z,hZ.trans (DFunLike.congr_fun hshift (terminalTime l)).symm,?_⟩
  exact H.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (mul_assoc _ _ _).symm)

end KS.Stability