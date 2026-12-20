import KS.Stability.Clamped.WallLeaf
open Set MeasureTheory
namespace KS.Stability
theorem WallCover.ordered {L R : ℝ → ℝ} {a b : ℝ} (C : WallCover L R a b) : a ≤ b := by
  induction C with
  | leaf hab _ _ _ _ _ _ => exact hab
  | join _ _ h j => exact h.trans j

/-- Compose the actual affine clamped operators across every wall crossing.
The estimate pays only the full elapsed time, irrespective of how many joins occur. -/
theorem clamped_piecewise_wall_flow (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (M : ℝ) (L R : ℝ → ℝ)
    {a b : ℝ} (C : WallCover L R a b) (ha : 0<a)
    (hw : ∀ t ∈ Icc a b,L t<R t)
    (hM : ∀ t ∈ Icc a b,∀ x ∈ Icc (L t) (R t),deriv (physicalKSHeightSlope φ hφ t) x ≤ M) :
    ∃ S : WallOp,WallFlow φ hφ M L R a b S ∧ ‖S‖ ≤ Real.exp ((1+M)*(b-a)/2) := by
  induction C with
  | leaf hab p v q e hL hR =>
    exact clamped_wall_leaf φ hφ M L R _ _ p v q e ha hab hL hR hw hM
  | join first second IH JH =>
    rename_i a b c
    have I : Icc a c ⊆ Icc a b := Icc_subset_Icc_right second.ordered
    have J : Icc c b ⊆ Icc a b := Icc_subset_Icc_left first.ordered
    obtain ⟨S,hS,B⟩ := IH ha (fun _ ht => hw _ (I ht)) (fun _ ht => hM _ (I ht))
    obtain ⟨Q,hQ,D⟩ := JH (ha.trans_le first.ordered) (fun _ ht => hw _ (J ht)) (fun _ ht => hM _ (J ht))
    refine ⟨Q.comp S,.join hS hQ,(Q.opNorm_comp_le S).trans ?_⟩
    refine (mul_le_mul D B (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
end KS.Stability