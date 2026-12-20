import KS.Stability.Estimates.TwoSidedMotherShell
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
noncomputable def twoTiltNorm (L R : C(ℝ,ℝ)) (p : CellL2) : ℝ :=
  ‖cellMulC ⟨fun y => Real.exp (L y),Real.continuous_exp.comp L.continuous⟩ p‖+
  ‖cellMulC ⟨fun y => Real.exp (R y),Real.continuous_exp.comp R.continuous⟩ p‖
noncomputable def motherJetNorm (L R : C(ℝ,ℝ)) (dm k : ℝ) (Q Q1 Q2 : CellL2) : ℝ :=
  k^2*twoTiltNorm L R Q + twoTiltNorm L R Q1/dm + twoTiltNorm L R Q2/dm^2

theorem mother_jet_shell_slots (D : NestedWallFamily T) (t : TimeInterval T)
    (x y L R : C(ℝ,ℝ)) (k K1 K2 δ : ℝ) (hk : 1≤k) (h1 : 0≤K1) (h2 : 0≤K2)
    (hx : ∀ z ∈ Icc (0:ℝ) 1, |x z|≤D.childWidth t*K1)
    (hy : ∀ z ∈ Icc (0:ℝ) 1, |y z|≤(D.childWidth t)^2*K2)
    (hs : ∀ z ∈ Icc (0:ℝ) 1,x z≠0 ∨ y z≠0 →
      let u := (D.childLeft t+D.childWidth t*z-D.motherLeft t)/D.motherWidth t
      δ≤L u ∨ δ≤R u) (Q Q1 Q2 : CellL2) :
    let d := D.childWidth t
    let m := D.motherWidth t
    let Y := Real.exp (-δ)*motherJetNorm L R m k Q Q1 Q2
    let q := D.reverse t Q
    let q1 := (d/m) • D.reverse t Q1
    let q2 := (d/m)^2 • D.reverse t Q2
    0≤Y ∧ ‖cellMulC x q‖≤d*K1*Y/k^2 ∧ ‖cellMulC y q‖≤d^2*K2*Y ∧
      ‖cellMulC x q1‖≤d^2*K1*Y ∧ ‖cellMulC x q2‖≤d^3*K1*Y ∧ ‖cellMulC y q2‖≤d^4*K2*Y := by
  intro d m Y q q1 q2
  have hd : 0<d := D.child_pos t
  have hm : 0<m := D.mother_pos t
  have kp := lt_of_lt_of_le zero_lt_one hk
  let N := motherJetNorm L R m k Q Q1 Q2
  have hn (p : CellL2) : 0≤twoTiltNorm L R p := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have a0 : k^2*twoTiltNorm L R Q≤N := (le_add_of_nonneg_right (div_nonneg (hn Q1) hm.le)).trans (le_add_of_nonneg_right (div_nonneg (hn Q2) (sq_nonneg _)))
  have a1 : twoTiltNorm L R Q1/m≤N := (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (hn Q))).trans (le_add_of_nonneg_right (div_nonneg (hn Q2) (sq_nonneg _)))
  have a2 : twoTiltNorm L R Q2/m^2≤N := le_add_of_nonneg_left (add_nonneg (mul_nonneg (sq_nonneg _) (hn Q)) (div_nonneg (hn Q1) hm.le))
  have H0 : twoTiltNorm L R Q≤N/k^2 := (le_div_iff₀ (sq_pos_of_pos kp)).mpr (by simpa only [mul_comm] using a0)
  have H0' : twoTiltNorm L R Q≤N := (le_mul_of_one_le_left (hn Q) (one_le_pow₀ hk)).trans a0
  have H1 := (div_le_iff₀ hm).mp a1
  have H2 := (div_le_iff₀ (sq_pos_of_pos hm)).mp a2
  have X (p : CellL2) := two_sided_mother_shell D t x L R (d*K1) δ
    (mul_nonneg hd.le h1) hx (fun z hz h => hs z hz (Or.inl h)) p
  have Z (p : CellL2) := two_sided_mother_shell D t y L R (d^2*K2) δ
    (mul_nonneg (sq_nonneg _) h2) hy (fun z hz h => hs z hz (Or.inr h)) p
  change ∀ p : CellL2,‖cellMulC x (D.reverse t p)‖≤(d*K1*Real.exp (-δ))*twoTiltNorm L R p at X
  change ∀ p : CellL2,‖cellMulC y (D.reverse t p)‖≤(d^2*K2*Real.exp (-δ))*twoTiltNorm L R p at Z
  have hxK := mul_nonneg (mul_nonneg hd.le h1) (Real.exp_pos (-δ)).le
  have hyK := mul_nonneg (mul_nonneg (sq_nonneg d) h2) (Real.exp_pos (-δ)).le
  refine ⟨mul_nonneg (Real.exp_pos _).le ((hn Q).trans H0'),?_,?_,?_,?_,?_⟩
  · exact (X Q).trans ((mul_le_mul_of_nonneg_left H0 hxK).trans_eq (by dsimp only [Y,N]; ring))
  · exact (Z Q).trans ((mul_le_mul_of_nonneg_left H0' hyK).trans_eq (by dsimp only [Y,N]; ring))
  · dsimp only [q1]; rw [map_smul,norm_smul,Real.norm_of_nonneg (div_nonneg hd.le hm.le)]
    apply (mul_le_mul_of_nonneg_left ((X Q1).trans (mul_le_mul_of_nonneg_left H1 hxK)) (div_nonneg hd.le hm.le)).trans_eq
    dsimp only [Y,N]; field_simp [hm.ne']
  · dsimp only [q2]; rw [map_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left ((X Q2).trans (mul_le_mul_of_nonneg_left H2 hxK)) (sq_nonneg _)).trans_eq
    dsimp only [Y,N]; field_simp [hm.ne']
  · dsimp only [q2]; rw [map_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left ((Z Q2).trans (mul_le_mul_of_nonneg_left H2 hyK)) (sq_nonneg _)).trans_eq
    dsimp only [Y,N]; field_simp [hm.ne']
end KS.Stability
