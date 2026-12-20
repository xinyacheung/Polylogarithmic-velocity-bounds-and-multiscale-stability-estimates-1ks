import KS.Stability.Estimates.PrimitiveNaturalDerivative
import KS.Stability.PhysicalSpace.SlopeNearCopy
import KS.Stability.PhysicalSpace.LinearizedHeightRestart
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- D2. A single terminal natural subwindow converts the actual incoming
compact-primitive mass into a near-cell bound for the original rough slope.
The only long-time input is measured at the preceding physical slice. -/
theorem slope_near_D2 (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s a : ℝ≥0) (hs : 0 < s) (k : ℝ) (hk : 1 ≤ k) (o W B : ℝ) (hW : 24 ≤ W)
    (i : ℤ) (hi : -1 ≤ i ∧ i ≤ 1) (f : realL2Space) :
    let l := slopeNaturalLag k
    let T := a+l
    let r := shiftTime (show a+l ≤ T from le_rfl) (initialTime l)
    let S := fun n : ℤ => Ico (o+(n:ℝ)*W) (o+((n:ℝ)+1)*W)
    0 ≤ B → 116*k^4*T.val ≤ W →
    (∀ v ∈ Icc (s:ℝ) ((s:ℝ)+T.val), ∀ x, |physicalKSHeightSlope φ hφ v x| ≤ k^3) →
    (∀ U : H1, ∀ P : C(TimeInterval T,H1), IsPhysicalLinearizedHeight φ hφ s T U P →
      (∀ᵐ x ∂volume, x ∉ Icc o (o+9*W) → h1ToL2 U x=0) →
      ‖h1ToL2 (P r)‖ ≤ B*‖h1ToL2 U‖) →
    (∀ᵐ x ∂volume, x ∉ Ico o (o+W) → f.val x=0) →
    ‖blockProjection (S i) measurableSet_Ico (slopeU φ hφ s T f (terminalTime T))‖ ≤
      (1+1536*k*W*B)*‖f‖ := by
  intro l T r S hB hwidth hcap hprim hf
  obtain ⟨U,P,hP,hU,hN,H⟩ := near_slope_remote_copy φ hφ s T hs k hk hcap o W hW hwidth i hi (terminalTime T) f hf
  have ha : a+l ≤ T := le_rfl
  have hsh := hP.shift φ hφ s T U P ha
  have hp := primitive_natural_derivative φ hφ (s+a) (add_pos_of_pos_of_nonneg hs a.property) k hk
    (P r) (P.comp (shiftTime ha)) hsh (by
      intro t x
      have h₀ : (s:ℝ) ≤ ((s+a:ℝ≥0):ℝ)+t.val := by
        change (s:ℝ) ≤ (s:ℝ)+(a:ℝ)+t.val
        exact (le_add_of_nonneg_right a.property).trans (le_add_of_nonneg_right t.property.1)
      have h₁ : ((s+a:ℝ≥0):ℝ)+t.val ≤ (s:ℝ)+T.val := by
        change (s:ℝ)+(a:ℝ)+t.val ≤ (s:ℝ)+((a:ℝ)+l.val)
        rw [add_assoc]; exact add_le_add le_rfl (add_le_add le_rfl t.property.2)
      exact hcap _ ⟨h₀,h₁⟩ x)
  have he : shiftTime ha (terminalTime l)=terminalTime T := Subtype.ext rfl
  change ‖h1D1 (P (shiftTime ha (terminalTime l)))‖ ≤ _ at hp
  rw [he] at hp
  have hbound := (hprim U P hP hU).trans (mul_le_mul_of_nonneg_left hN hB)
  have hjet := hp.trans (mul_le_mul_of_nonneg_left hbound (show 0 ≤ 192*k by linarith))
  refine H.trans ((add_le_add hjet le_rfl).trans_eq ?_)
  ring

end KS.Stability
