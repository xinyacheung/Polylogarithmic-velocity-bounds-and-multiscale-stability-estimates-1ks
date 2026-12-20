import KS.Stability.Estimates.NestedActualWallShell
import KS.Stability.Clamped.ExponentialJet

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

noncomputable def ancestorExpC (B : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun x => Real.exp (B x),Real.continuous_exp.comp B.continuous⟩
noncomputable def ancestorExp (B : C(ℝ,ℝ)) : CellL2 →L[ℝ] CellL2 :=
  cellMulC (ancestorExpC B)

theorem ancestor_exp_opposite_inner (B : C(ℝ,ℝ)) (p q : CellL2) :
    inner ℝ (ancestorExp B p) (ancestorExp (-B) q)=inner ℝ p q := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cell_mulC_ae (ancestorExpC B) p,
    cell_mulC_ae (ancestorExpC (-B)) q] with x hp hq
  simp only [Real.inner_apply]
  change (cellMulC (ancestorExpC B) p) x *
    (cellMulC (ancestorExpC (-B)) q) x=p x*q x
  rw [hp,hq]
  change (Real.exp (B x)*p x)*(Real.exp (-(B x))*q x)=p x*q x
  calc _ = (Real.exp (B x)*Real.exp (-(B x)))*(p x*q x) := by ring
       _ = _ := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

theorem ancestor_exp_inverse (B : C(ℝ,ℝ)) (p : CellL2) :
    ancestorExp B (ancestorExp (-B) p)=p := by
  apply Lp.ext
  filter_upwards [cell_mulC_ae (ancestorExpC B) (ancestorExp (-B) p),
    cell_mulC_ae (ancestorExpC (-B)) p] with x h₁ h₂
  change (cellMulC (ancestorExpC B) (ancestorExp (-B) p)) x=p x
  rw [h₁]
  change Real.exp (B x)*(cellMulC (ancestorExpC (-B)) p) x=p x
  rw [h₂]
  change Real.exp (B x)*(Real.exp (-(B x))*p x)=p x
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

theorem ancestor_exp_comm (B a : C(ℝ,ℝ)) (p : CellL2) :
    cellMulC a (ancestorExp B p)=ancestorExp B (cellMulC a p) :=
  mulC_commute a (ancestorExpC B) p

theorem ancestor_exp_coeff_product (B a : C(ℝ,ℝ)) (p : CellL2) :
    cellMulC (ancestorExpC B*a) p=ancestorExp B (cellMulC a p) := by
  apply Lp.ext
  filter_upwards [cell_mulC_ae (ancestorExpC B*a) p,
    cell_mulC_ae (ancestorExpC B) (cellMulC a p),cell_mulC_ae a p]
      with x h₁ h₂ h₃
  change (cellMulC (ancestorExpC B*a) p) x=
    (cellMulC (ancestorExpC B) (cellMulC a p)) x
  rw [h₁,h₂,h₃]
  simp only [ContinuousMap.mul_apply,mul_assoc]

noncomputable def ancestorFirst (A : C(ℝ,ℝ)) (p dp : CellL2) : CellL2 :=
  dp+cellMulC A p
noncomputable def ancestorSecond (A A' : C(ℝ,ℝ)) (p dp z : CellL2) : CellL2 :=
  z+(2:ℝ) • cellMulC A dp+cellMulC (A*A+A') p

/-- Full product jet, with only B', B'' and NO higher derivatives of B.
This smooth-coefficient entry has a separate strong-limit closure below. -/
theorem ancestor_exp_jet {p dp z : CellL2} (H : CellZeroTraceJet p dp z)
    (B A A' : C(ℝ,ℝ)) (hB : ∀ x,HasDerivAt B (A x) x)
    (hA : ∀ x,HasDerivAt A (A' x) x) :
    CellZeroTraceJet (ancestorExp B p)
      (ancestorExp B (ancestorFirst A p dp))
      (ancestorExp B (ancestorSecond A A' p dp z)) := by
  have h₁ : ∀ x,HasDerivAt (ancestorExpC B) ((ancestorExpC B*A) x) x := by
    intro x
    simpa only [ancestorExpC,ContinuousMap.coe_mk,ContinuousMap.mul_apply,mul_comm]
      using (hB x).exp
  have h₂ : ∀ x,HasDerivAt (ancestorExpC B*A)
      ((ancestorExpC B*(A*A+A')) x) x := by
    intro x
    convert (h₁ x).mul (hA x) using 1
    simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply]
    ring
  have h := zero_trace_jet_mul H (ancestorExpC B)
    (ancestorExpC B*A) (ancestorExpC B*(A*A+A')) h₁ h₂
  simpa only [ancestorExp,ancestorFirst,ancestorSecond,map_add,map_smul,
    ancestor_exp_coeff_product] using h

/-- The weak double-zero-trace jet is closed under actual L² convergence.
This is the admissible limit interface, not a new classical-derivative premise. -/
theorem ancestor_jet_strong_limit (p dp z : ℕ → CellL2)
    (P DP Z : CellL2) (H : ∀ n,CellZeroTraceJet (p n) (dp n) (z n))
    (hp : Tendsto p atTop (𝓝 P)) (hdp : Tendsto dp atTop (𝓝 DP))
    (hz : Tendsto z atTop (𝓝 Z)) : CellZeroTraceJet P DP Z := by
  have close (u v : ℕ → CellL2) (U V : CellL2)
      (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
      (h : ∀ n,CellZeroTraceDerivative (u n) (v n)) :
      CellZeroTraceDerivative U V := by
    intro g dg hgd
    have h₁ : Tendsto (fun n => inner ℝ (u n) (cellRestrict dg)) atTop (𝓝 (inner ℝ U (cellRestrict dg))) := hu.inner tendsto_const_nhds
    have h₂ : Tendsto (fun n => -inner ℝ (v n) (cellRestrict g)) atTop (𝓝 (-inner ℝ V (cellRestrict g))) := (hv.inner tendsto_const_nhds).neg
    exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall (fun n => (h n g dg hgd).symm)))
  exact ⟨close p dp P DP hp hdp (fun n => (H n).1),
    close dp z DP Z hdp hz (fun n => (H n).2)⟩

/-- The already verified five physical shell slots. Their common B cancels
at the same point; no e^(osc B) factor is introduced. -/
noncomputable def ancestorShell (d : ℝ) (χ1 χ2 b : C(ℝ,ℝ))
    (p p1 p2 q q1 q2 : CellL2) : ℝ :=
  -d⁻¹^4*inner ℝ p2 ((2:ℝ) • cellMulC χ1 q1+cellMulC χ2 q)+
  d⁻¹^4*inner ℝ ((2:ℝ) • cellMulC χ1 p1+cellMulC χ2 p) q2+
  d⁻¹^2*(inner ℝ p1 (cellMulC χ1 q)-inner ℝ (cellMulC χ1 p) q1)-
  inner ℝ (cellMulC b (cellMulC χ1 p)) q

theorem ancestor_common_shell_cancel (B : C(ℝ,ℝ)) (d : ℝ)
    (χ1 χ2 b : C(ℝ,ℝ)) (F F1 F2 G G1 G2 : CellL2) :
    ancestorShell d χ1 χ2 b
      (ancestorExp B F) (ancestorExp B F1) (ancestorExp B F2)
      (ancestorExp (-B) G) (ancestorExp (-B) G1) (ancestorExp (-B) G2)=
    ancestorShell d χ1 χ2 b F F1 F2 G G1 G2 := by
  simp only [ancestorShell,ancestor_exp_comm,inner_add_right,inner_smul_right,
    inner_add_left,real_inner_smul_left,ancestor_exp_opposite_inner]

/-- Source 19's D+ / D- formula, with the opposite sign of A' retained in
the mother slot. G is NOT required to be clamped on the child interval. -/
theorem ancestor_covariant_shell (B A A' : C(ℝ,ℝ)) (d : ℝ)
    (χ1 χ2 b : C(ℝ,ℝ)) (F Fx Fxx G Gx Gxx : CellL2) :
    ancestorShell d χ1 χ2 b
      (ancestorExp B F) (ancestorExp B (ancestorFirst A F Fx))
      (ancestorExp B (ancestorSecond A A' F Fx Fxx))
      (ancestorExp (-B) G) (ancestorExp (-B) (ancestorFirst (-A) G Gx))
      (ancestorExp (-B) (ancestorSecond (-A) (-A') G Gx Gxx))=
    ancestorShell d χ1 χ2 b F (ancestorFirst A F Fx)
      (ancestorSecond A A' F Fx Fxx) G (ancestorFirst (-A) G Gx)
      (ancestorSecond (-A) (-A') G Gx Gxx) :=
  ancestor_common_shell_cancel B d χ1 χ2 b F _ _ G _ _

end KS.Stability

