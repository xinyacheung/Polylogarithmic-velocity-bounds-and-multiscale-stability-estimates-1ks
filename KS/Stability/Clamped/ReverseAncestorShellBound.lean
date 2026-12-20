import KS.Stability.Clamped.ReverseAncestorPhysical
import KS.Stability.PhysicalSpace.ActualDaviesShellCost

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}

set_option maxHeartbeats 650000 in
/-- Source 19's first spatial consumer for a genuine nonzero physical B.
Only the mother receives the two Davies tilts. The six returned slots are
the SAME original derivatives weighted with opposite ancestor signs.
No ancestor supremum, wall-width ratio, or highest background rate is
inserted into the coefficient. Their time-graph payment is NOT asserted. -/
theorem ancestor_actual_shell_bound
    (D : NestedWallFamily T) (t : TimeInterval T) (B : C(ℝ,ℝ))
    (b x y L R : C(ℝ,ℝ)) (k K1 K2 δ : ℝ) (hk : 1≤k) (h1 : 0≤K1) (h2 : 0≤K2)
    (hx : ∀ z ∈ Icc (0:ℝ) 1,|x z|≤D.childWidth t*K1)
    (hy : ∀ z ∈ Icc (0:ℝ) 1,|y z|≤(D.childWidth t)^2*K2)
    (hb : ∀ z ∈ Icc (0:ℝ) 1,|b z|≤k^3/D.childWidth t)
    (hsep : ∀ z ∈ Icc (0:ℝ) 1,x z≠0 ∨ y z≠0 →
      let u := (D.childLeft t+D.childWidth t*z-D.motherLeft t)/D.motherWidth t
      δ≤L u ∨ δ≤R u)
    (p p1 p2 Q Q1 Q2 : CellL2) :
    let d := D.childWidth t
    let m := D.motherWidth t
    let Bc := ancestorPhysical B (D.childLeft t) d
    let Bm := ancestorPhysical B (D.motherLeft t) m
    let X := childJetNorm d (ancestorExp (-Bc) p)
      (ancestorExp (-Bc) p1) (ancestorExp (-Bc) p2)
    let Y := motherJetNorm L R m k (ancestorExp Bm Q)
      (ancestorExp Bm Q1) (ancestorExp Bm Q2)
    |ancestorShell d x y b p p1 p2 (D.reverse t Q)
      ((d/m) • D.reverse t Q1) ((d/m)^2 • D.reverse t Q2)|≤
      ((6+k)*K1+2*K2)*X*(Real.exp (-δ)*Y) := by
  intro d m Bc Bm X Y
  let F := ancestorExp (-Bc) p
  let F1 := ancestorExp (-Bc) p1
  let F2 := ancestorExp (-Bc) p2
  let G := ancestorExp Bm Q
  let G1 := ancestorExp Bm Q1
  let G2 := ancestorExp Bm Q2
  have hd : 0<d := D.child_pos t
  have htrans (Z : CellL2) : ancestorExp Bc (D.reverse t Z)=
      D.reverse t (ancestorExp Bm Z) :=
    (ancestor_physical_transfer B (D.childLeft t) d (D.motherLeft t) m
      (D.child_pos t) (D.mother_pos t) (D.nested t) Z).symm
  rw [ancestor_shell_actual_rewrite Bc]
  simp only [map_smul,htrans]
  have H := one_sided_shell_bound (d⁻¹^4) (d⁻¹^2) (by positivity) (sq_nonneg _)
    b x y F F1 F2 (D.reverse t G) ((d/m) • D.reverse t G1) ((d/m)^2 • D.reverse t G2)
  have hbp := shell_multiplier_cap b (k^3/d)
    (div_nonneg (pow_nonneg (zero_le_one.trans hk) _) hd.le) hb F
  have H' := H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hbp
    (norm_nonneg (cellMulC x (D.reverse t G)))))
  apply H'.trans
  have h0 : ‖F‖≤X := (le_add_of_nonneg_right (div_nonneg (norm_nonneg F1) hd.le)).trans
    (le_add_of_nonneg_right (div_nonneg (norm_nonneg F2) (sq_nonneg d)))
  have hf1 : ‖F1‖/d≤X := (le_add_of_nonneg_left (norm_nonneg F)).trans
    (le_add_of_nonneg_right (div_nonneg (norm_nonneg F2) (sq_nonneg d)))
  have hf2 : ‖F2‖/d^2≤X := le_add_of_nonneg_left
    (add_nonneg (norm_nonneg F) (div_nonneg (norm_nonneg F1) hd.le))
  obtain ⟨hY,q01,q02,q11,q21,q22⟩ := mother_jet_shell_slots D t x y L R k K1 K2 δ
    hk h1 h2 hx hy hsep G G1 G2
  exact shell_physical_scale d (k^3) k K1 K2 X (Real.exp (-δ)*Y) hd
    (pow_nonneg (zero_le_one.trans hk) _) hk le_rfl h1 h2 ((norm_nonneg _).trans h0) hY
    _ _ _ _ _ _ _ _
    ⟨norm_nonneg _,h0⟩ ⟨norm_nonneg _,by simpa only [mul_comm X] using (div_le_iff₀ hd).mp hf1⟩
    ⟨norm_nonneg _,by simpa only [mul_comm X] using (div_le_iff₀ (sq_pos_of_pos hd)).mp hf2⟩
    ⟨norm_nonneg _,q01⟩ ⟨norm_nonneg _,q02⟩ ⟨norm_nonneg _,q11⟩
    ⟨norm_nonneg _,q21⟩ ⟨norm_nonneg _,q22⟩

end KS.Stability

