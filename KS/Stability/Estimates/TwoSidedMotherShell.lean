import KS.Stability.Estimates.MotherShellWeight
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
/-- A receiver may sit between two lateral shells. Opposite mother tilts
cover both without assuming the same affine tilt increases on both sides. -/
theorem two_sided_mother_shell (D : NestedWallFamily T) (t : TimeInterval T)
    (x L R : C(ℝ,ℝ)) (K d : ℝ) (hK : 0≤K) (hx : ∀ y ∈ Icc (0:ℝ) 1, |x y|≤K)
    (hp : ∀ y ∈ Icc (0:ℝ) 1,x y≠0 → let z := (D.childLeft t+D.childWidth t*y-D.motherLeft t)/D.motherWidth t
      d≤L z ∨ d≤R z) (p : CellL2) :
    let a : C(ℝ,ℝ) := ⟨fun y => Real.exp (L y),Real.continuous_exp.comp L.continuous⟩
    let b : C(ℝ,ℝ) := ⟨fun y => Real.exp (R y),Real.continuous_exp.comp R.continuous⟩
    ‖cellMulC x (D.reverse t p)‖≤(K*Real.exp (-d))*(‖cellMulC a p‖+‖cellMulC b p‖) := by
  intro a b
  let c := a+b
  have pos (z : ℝ) : 0<c z := add_pos (Real.exp_pos _) (Real.exp_pos _)
  let J : C(ℝ,ℝ) := ⟨fun z => Real.log (c z),c.continuous.log (fun z => (pos z).ne')⟩
  have hw (z : ℝ) : Real.exp (J z)=c z := Real.exp_log (pos z)
  have hs (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) (h : x y≠0) :
      d≤J ((D.childLeft t+D.childWidth t*y-D.motherLeft t)/D.motherWidth t) := by
    let z := (D.childLeft t+D.childWidth t*y-D.motherLeft t)/D.motherWidth t
    apply Real.exp_le_exp.mp
    rw [hw]
    rcases hp y hy h with hL|hR
    · exact (Real.exp_le_exp.mpr hL).trans (le_add_of_nonneg_right (Real.exp_pos (R z)).le)
    · exact (Real.exp_le_exp.mpr hR).trans (le_add_of_nonneg_left (Real.exp_pos (L z)).le)
  have H := mother_shell_weight D t x J K d hK hx hs p
  let w : C(ℝ,ℝ) := ⟨fun z => Real.exp (J z),Real.continuous_exp.comp J.continuous⟩
  have he : cellMulC w p=cellMulC a p+cellMulC b p := by
    apply Lp.ext
    filter_upwards [cell_mulC_ae w p,cell_mulC_ae a p,cell_mulC_ae b p,
      Lp.coeFn_add (cellMulC a p) (cellMulC b p)] with z hz ha hb he
    rw [hz,he,Pi.add_apply,ha,hb]
    change Real.exp (J z)*p z=_; rw [hw]; exact add_mul _ _ _
  change ‖cellMulC x (D.reverse t p)‖≤_*‖cellMulC w p‖ at H
  rw [he] at H
  exact H.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hK (Real.exp_pos _).le))
end KS.Stability