import KS.Stability.Clamped.ReverseZeroExtensionJet
import KS.Stability.Clamped.ReverseAncestorSpatial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open Set Filter MeasureTheory
open scoped NNReal ENNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- The actual a.e. derivative of a Lipschitz coefficient, multiplied by an L2 column. -/
theorem lipschitz_deriv_product_memLp (A : C(ℝ,ℝ)) {K : ℝ≥0}
    (hA : LipschitzWith K A) (p : CellL2) :
    MemLp (fun x => deriv (A : ℝ → ℝ) x*p x) 2 cellMeasure := by
  have hD : MemLp (deriv (A : ℝ → ℝ)) ∞ cellMeasure :=
    memLp_top_of_bound (aestronglyMeasurable_deriv _ _) K
      (Eventually.of_forall (fun _ => norm_deriv_le_of_lipschitz hA))
  exact hD.fun_mul (Lp.memLp p)

noncomputable def lipschitzDerivProduct (A : C(ℝ,ℝ)) {K : ℝ≥0}
    (hA : LipschitzWith K A) (p : CellL2) : CellL2 :=
  (lipschitz_deriv_product_memLp A hA p).toLp _

theorem lipschitz_deriv_product_ae (A : C(ℝ,ℝ)) {K : ℝ≥0}
    (hA : LipschitzWith K A) (p : CellL2) :
    lipschitzDerivProduct A hA p =ᵐ[cellMeasure]
      fun x => deriv (A : ℝ → ℝ) x*p x :=
  (lipschitz_deriv_product_memLp A hA p).coeFn_toLp

/-- A Lipschitz multiplier against a genuine C1 zero-trace column.
The derivative of the multiplier is only measurable, not continuous. -/
theorem lipschitz_C1_zero_product
    (A P DP : C(ℝ,ℝ)) {K : ℝ≥0} (hA : LipschitzWith K A)
    (p dp : CellL2) (hp : p =ᵐ[cellMeasure] P)
    (hdp : dp =ᵐ[cellMeasure] DP)
    (hP : ∀ x, HasDerivAt P (DP x) x) (h0 : P 0=0) (h1 : P 1=0) :
    CellZeroTraceDerivative (cellMulC A p)
      (cellMulC A dp+lipschitzDerivProduct A hA p) := by
  intro g dg hg
  have pc : ContDiff ℝ 1 (P : ℝ → ℝ) :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hP x).differentiableAt,
      (show deriv (P : ℝ → ℝ)=DP from funext (fun x => (hP x).deriv)) ▸ DP.continuous⟩
  have gc : ContDiff ℝ 1 (g : ℝ → ℝ) :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hg x).differentiableAt,
      (show deriv (g : ℝ → ℝ)=dg from funext (fun x => (hg x).deriv)) ▸ dg.continuous⟩
  have ac := hA.lipschitzOnWith.absolutelyContinuousOnInterval (a := (0:ℝ)) (b := 1)
  have ibp := (ac.fun_mul pc.contDiffOn.absolutelyContinuousOnInterval).integral_mul_deriv_eq_deriv_mul
    gc.contDiffOn.absolutelyContinuousOnInterval
  have ap : cellMulC A p =ᵐ[cellMeasure] fun x => A x*P x := by
    filter_upwards [cell_mulC_ae A p,hp] with x hx hy
    rw [hx,hy]
  have adp : cellMulC A dp+lipschitzDerivProduct A hA p =ᵐ[cellMeasure]
      fun x => A x*DP x+deriv (A : ℝ → ℝ) x*P x := by
    filter_upwards [Lp.coeFn_add (cellMulC A dp) (lipschitzDerivProduct A hA p),
      cell_mulC_ae A dp,lipschitz_deriv_product_ae A hA p,hp,hdp]
      with x ha hb hc hd he
    rw [ha,Pi.add_apply,hb,hc,hd,he]
  rw [cell_inner_from_reps ap.symm (cell_restrict_ae dg).symm,
    cell_inner_from_reps adp.symm (cell_restrict_ae g).symm]
  have dprod : deriv (fun x => A x*P x) =ᵐ[volume]
      fun x => A x*DP x+deriv (A : ℝ → ℝ) x*P x := by
    filter_upwards [hA.ae_differentiableAt_real] with x hx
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

/-- Actual H2 product for a C1 multiplier whose first derivative is Lipschitz.
Both zero traces survive; the last slot uses the true measurable derivative. -/
theorem zero_trace_jet_C1_lipschitz_mul {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) (q dq : C(ℝ,ℝ))
    (hq : ∀ x, HasDerivAt q (dq x) x) {K : ℝ≥0} (hdq : LipschitzWith K dq) :
    CellZeroTraceJet (cellMulC q p)
      (cellMulC q dp+cellMulC dq p)
      (cellMulC q z+(2:ℝ) • cellMulC dq dp+lipschitzDerivProduct dq hdq p) := by
  have hrep := zero_trace_jet_C1 H
  have hrough := lipschitz_C1_zero_product dq (jetRep z) (jetDRep z) hdq p dp
    hrep.valueRep hrep.derivativeRep hrep.derivative
    (hrep.outside 0 (Or.inl le_rfl)).1 (hrep.outside 1 (Or.inr le_rfl)).1
  refine ⟨zero_trace_derivative_mul H.1 q dq hq,?_⟩
  have ht := zero_trace_derivative_add (zero_trace_derivative_mul H.2 q dq hq) hrough
  have he : (cellMulC q z+cellMulC dq dp)+
      (cellMulC dq dp+lipschitzDerivProduct dq hdq p)=
      cellMulC q z+(2:ℝ) • cellMulC dq dp+lipschitzDerivProduct dq hdq p := by
    rw [two_smul]; abel
  rwa [he] at ht

end KS.Stability
