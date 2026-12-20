import KS.Stability.PhysicalSpace.SlopeDaviesCells
import KS.Stability.Estimates.UnitFarClocks
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- For every near receiver and every sharp real source the remote copy
costs at most one source norm. The remaining term is precisely the true
physical spatial derivative of the compact primitive flow. -/
theorem near_slope_remote_copy (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (k : ℝ) (hk : 1 ≤ k)
    (hcap : ∀ r ∈ Icc (s:ℝ) ((s:ℝ)+T.val), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3)
    (a W : ℝ) (hW : 24 ≤ W) (hwidth : 116*k^4*T.val ≤ W) (i : ℤ)
    (hi : -1 ≤ i ∧ i ≤ 1) (t : TimeInterval T) (f : realL2Space)
    (hf : ∀ᵐ x ∂volume, x ∉ Ico a (a+W) → f.val x = 0) :
    let S := fun n : ℤ => Ico (a+(n:ℝ)*W) (a+((n:ℝ)+1)*W)
    ∃ (U : H1) (P : C(TimeInterval T,H1)), IsPhysicalLinearizedHeight φ hφ s T U P ∧
      (∀ᵐ x ∂volume, x ∉ Icc a (a+9*W) → h1ToL2 U x=0) ∧ ‖h1ToL2 U‖ ≤ 8*W*‖f‖ ∧
      ‖blockProjection (S i) measurableSet_Ico (slopeU φ hφ s T f t)‖ ≤
        ‖h1D1 (P t)‖+‖f‖ := by
  intro S
  have hp : 0 < W := by linarith
  obtain ⟨g,U,P,hg,hgS,hP,hU,hN,hcopy⟩ := conservative_copy_identity φ hφ s T a W hp f hf
  have hfar : 2 ≤ (i-8).natAbs := by omega
  have hg₈ : ∀ᵐ x ∂volume, x ∉ S 8 → g.val x=0 := by
    simpa only [S,Int.cast_ofNat,Nat.reduceAdd,show (8:ℝ)+1=9 by norm_num] using hgS
  have H := slope_far_window φ hφ s T hs k hk hcap a W hp hwidth i 8 hfar t g hg₈
  have hcl := (unit_far_clocks W hW).1 i ({8} : Finset ℤ)
  simp only [Finset.sum_singleton,ite_eq_left hfar] at hcl
  have H' : ‖blockProjection (S i) measurableSet_Ico (slopeU φ hφ s T g t)‖ ≤ ‖f‖ := by
    rw [← hg]; exact H.trans (by simpa using mul_le_mul_of_nonneg_right hcl (norm_nonneg g))
  let B := blockProjection (S i) measurableSet_Ico
  have hcontract (p : L2) : ‖B p‖ ≤ ‖p‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [block_projection_ae (S i) measurableSet_Ico p] with x hx
    change ‖(blockProjection (S i) measurableSet_Ico p) x‖ ≤ _
    rw [hx]; by_cases hm : x ∈ S i <;> simp [hm]
  have hsum : slopeU φ hφ s T f t = h1D1 (P t)+slopeU φ hφ s T g t :=
    congrArg (fun Z : Trajectory T => Z t) hcopy
  refine ⟨U,P,hP,hU,hN,?_⟩
  rw [hsum,map_add]
  exact (norm_add_le ..).trans (add_le_add (hcontract _) H')

end KS.Stability
