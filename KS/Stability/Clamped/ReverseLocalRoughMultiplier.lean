import KS.Stability.Clamped.ReverseRoughMultiplier

open Set Filter MeasureTheory
open scoped NNReal ENNReal ContDiff Topology InnerProduct
namespace KS.Stability

noncomputable def weakDerivProduct (A : C(ℝ,ℝ))
    (hD : MemLp (deriv (A : ℝ → ℝ)) ∞ cellMeasure) (p : CellL2) : CellL2 :=
  (hD.fun_mul (Lp.memLp p)).toLp _

theorem weak_deriv_product_ae (A : C(ℝ,ℝ))
    (hD : MemLp (deriv (A : ℝ → ℝ)) ∞ cellMeasure) (p : CellL2) :
    weakDerivProduct A hD p =ᵐ[cellMeasure] fun x => deriv (A : ℝ → ℝ) x*p x :=
  (hD.fun_mul (Lp.memLp p)).coeFn_toLp

/-- Local AC qualification is sufficient: the continuation of an exponential
weight outside the protected cell need not be globally Lipschitz. -/
theorem local_AC_C1_zero_product
    (A P DP : C(ℝ,ℝ)) (hAC : AbsolutelyContinuousOnInterval (A : ℝ → ℝ) 0 1)
    (hDA : ∀ᵐ x ∂volume, DifferentiableAt ℝ (A : ℝ → ℝ) x)
    (hD : MemLp (deriv (A : ℝ → ℝ)) ∞ cellMeasure)
    (p dp : CellL2) (hp : p =ᵐ[cellMeasure] P)
    (hdp : dp =ᵐ[cellMeasure] DP)
    (hP : ∀ x, HasDerivAt P (DP x) x) (h0 : P 0=0) (h1 : P 1=0) :
    CellZeroTraceDerivative (cellMulC A p)
      (cellMulC A dp+weakDerivProduct A hD p) := by
  intro g dg hg
  have pc : ContDiff ℝ 1 (P : ℝ → ℝ) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (hP x).differentiableAt,?_⟩
    rw [show deriv (P : ℝ → ℝ)=DP from funext (fun x => (hP x).deriv)]
    exact DP.continuous
  have gc : ContDiff ℝ 1 (g : ℝ → ℝ) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (hg x).differentiableAt,?_⟩
    rw [show deriv (g : ℝ → ℝ)=dg from funext (fun x => (hg x).deriv)]
    exact dg.continuous
  have ibp := (hAC.fun_mul pc.contDiffOn.absolutelyContinuousOnInterval).integral_mul_deriv_eq_deriv_mul
    gc.contDiffOn.absolutelyContinuousOnInterval
  have ap : cellMulC A p =ᵐ[cellMeasure] fun x => A x*P x := by
    filter_upwards [cell_mulC_ae A p,hp] with x hx hy
    rw [hx,hy]
  have adp : cellMulC A dp+weakDerivProduct A hD p =ᵐ[cellMeasure]
      fun x => A x*DP x+deriv (A : ℝ → ℝ) x*P x := by
    filter_upwards [Lp.coeFn_add (cellMulC A dp) (weakDerivProduct A hD p),
      cell_mulC_ae A dp,weak_deriv_product_ae A hD p,hp,hdp]
      with x ha hb hc hd he
    rw [ha,Pi.add_apply,hb,hc,hd,he]
  rw [cell_inner_from_reps ap.symm (cell_restrict_ae dg).symm,
    cell_inner_from_reps adp.symm (cell_restrict_ae g).symm]
  have dprod : deriv (fun x => A x*P x) =ᵐ[volume]
      fun x => A x*DP x+deriv (A : ℝ → ℝ) x*P x := by
    filter_upwards [hDA] with x hx
    change deriv ((A : ℝ → ℝ)*(P : ℝ → ℝ)) x = _
    rw [(hx.hasDerivAt.mul (hP x)).deriv]
    ring
  have dg_eq : deriv (g : ℝ → ℝ)=dg := funext (fun x => (hg x).deriv)
  change (∫ x in (0:ℝ)..1, (A x*P x)*deriv (g : ℝ → ℝ) x)=
    (A 1*P 1)*g 1-(A 0*P 0)*g 0-
      ∫ x in (0:ℝ)..1, deriv (fun x => A x*P x) x*g x at ibp
  rw [dg_eq,h0,h1] at ibp
  simp only [mul_zero,zero_mul,sub_self,zero_sub] at ibp
  rw [ibp]
  congr 1
  exact intervalIntegral.integral_congr_ae (dprod.mono (fun x hx _ => by rw [hx]))

theorem zero_trace_jet_local_AC_mul {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) (q dq : C(ℝ,ℝ))
    (hq : ∀ x, HasDerivAt q (dq x) x)
    (hAC : AbsolutelyContinuousOnInterval (dq : ℝ → ℝ) 0 1)
    (hDA : ∀ᵐ x ∂volume, DifferentiableAt ℝ (dq : ℝ → ℝ) x)
    (hD : MemLp (deriv (dq : ℝ → ℝ)) ∞ cellMeasure) :
    CellZeroTraceJet (cellMulC q p)
      (cellMulC q dp+cellMulC dq p)
      (cellMulC q z+(2:ℝ) • cellMulC dq dp+weakDerivProduct dq hD p) := by
  have hrep := zero_trace_jet_C1 H
  have hrough := local_AC_C1_zero_product dq (jetRep z) (jetDRep z)
    hAC hDA hD p dp hrep.valueRep hrep.derivativeRep hrep.derivative
    (hrep.outside 0 (Or.inl le_rfl)).1 (hrep.outside 1 (Or.inr le_rfl)).1
  refine ⟨zero_trace_derivative_mul H.1 q dq hq,?_⟩
  have ht := zero_trace_derivative_add (zero_trace_derivative_mul H.2 q dq hq) hrough
  have he : (cellMulC q z+cellMulC dq dp)+
      (cellMulC dq dp+weakDerivProduct dq hD p)=
      cellMulC q z+(2:ℝ) • cellMulC dq dp+weakDerivProduct dq hD p := by
    rw [two_smul]; abel
  rwa [he] at ht

/-- Every continuous coefficient is essentially bounded on this one cell.
This qualification constant is not inserted into a growth rate. -/
theorem continuous_cell_memLp_top (q : C(ℝ,ℝ)) :
    MemLp (q : ℝ → ℝ) ∞ cellMeasure := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) q.continuous.continuousOn
  apply memLp_top_of_bound q.continuous.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with x hx
  exact hC x ⟨hx.1.le,hx.2⟩

/-- The actual exponential derivative is AC and has bounded measurable weak
derivative on the cell, for C1 B and Lipschitz B'. -/
theorem ancestor_exp_rough_qualification (B A : C(ℝ,ℝ))
    (hB : ∀ x, HasDerivAt B (A x) x) {K : ℝ≥0} (hA : LipschitzWith K A) :
    let E := ancestorExpC B
    AbsolutelyContinuousOnInterval ((E*A) : ℝ → ℝ) 0 1 ∧
    (∀ᵐ x ∂volume, DifferentiableAt ℝ ((E*A) : ℝ → ℝ) x) ∧
    MemLp (deriv ((E*A) : ℝ → ℝ)) ∞ cellMeasure := by
  let E := ancestorExpC B
  have bc : ContDiff ℝ 1 (B : ℝ → ℝ) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (hB x).differentiableAt,?_⟩
    rw [show deriv (B : ℝ → ℝ)=A from funext (fun x => (hB x).deriv)]
    exact A.continuous
  have ec : ContDiff ℝ 1 (E : ℝ → ℝ) := Real.contDiff_exp.comp bc
  have ed (x : ℝ) : HasDerivAt E (E x*A x) x := by
    simpa only [E,ancestorExpC,ContinuousMap.coe_mk,mul_comm] using (hB x).exp
  have hd : deriv ((E*A) : ℝ → ℝ) =ᵐ[volume]
      fun x => E x*(A x*A x+deriv (A : ℝ → ℝ) x) := by
    filter_upwards [hA.ae_differentiableAt_real] with x hx
    have he := ((ed x).mul hx.hasDerivAt).deriv
    change deriv ((E*A) : ℝ → ℝ) x=(E x*A x)*A x+E x*deriv (A : ℝ → ℝ) x at he
    rw [he]
    ring
  have hda : MemLp (deriv (A : ℝ → ℝ)) ∞ cellMeasure :=
    memLp_top_of_bound (aestronglyMeasurable_deriv _ _) K
      (Eventually.of_forall (fun _ => norm_deriv_le_of_lipschitz hA))
  refine ⟨ec.contDiffOn.absolutelyContinuousOnInterval.fun_mul
    hA.lipschitzOnWith.absolutelyContinuousOnInterval,?_,?_⟩
  · filter_upwards [hA.ae_differentiableAt_real] with x hx
    exact (ed x).differentiableAt.mul hx
  · have hh : MemLp (fun x => E x*(A x*A x+deriv (A : ℝ → ℝ) x)) ∞ cellMeasure :=
      (continuous_cell_memLp_top E).fun_mul
      (((continuous_cell_memLp_top A).fun_mul (continuous_cell_memLp_top A)).add hda)
    exact hh.ae_eq (ae_restrict_of_ae hd.symm)

/-- Real protected-ancestor H2 multiplier, with no B'' continuity assumption.
This can be applied to either sign, or to 2B for the actual energy test. -/
theorem ancestor_exp_rough_jet {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) (B A : C(ℝ,ℝ))
    (hB : ∀ x, HasDerivAt B (A x) x) {K : ℝ≥0} (hA : LipschitzWith K A) :
    let E := ancestorExpC B
    let hD := (ancestor_exp_rough_qualification B A hB hA).2.2
    CellZeroTraceJet (ancestorExp B p)
      (cellMulC E dp+cellMulC (E*A) p)
      (cellMulC E z+(2:ℝ) • cellMulC (E*A) dp+weakDerivProduct (E*A) hD p) := by
  obtain ⟨hac,hae,hm⟩ := ancestor_exp_rough_qualification B A hB hA
  apply zero_trace_jet_local_AC_mul H (ancestorExpC B) (ancestorExpC B*A) _ hac hae hm
  intro x
  simpa only [ancestorExpC,ContinuousMap.coe_mk,ContinuousMap.mul_apply,mul_comm] using (hB x).exp

end KS.Stability
