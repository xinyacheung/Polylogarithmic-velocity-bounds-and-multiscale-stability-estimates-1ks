import KS.Stability.Clamped.CurvatureSlicesTransferCutoff
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Zero extension as a function. Its endpoint values are irrelevant to all
Lebesgue statements; the weak trace identities control boundary measures. -/
noncomputable def cellZeroExtend (p : CellL2) : ℝ → ℝ :=
  (Ioc (0:ℝ) 1).indicator (p : ℝ → ℝ)

theorem cell_zero_extend_memLp (p : CellL2) :
    MemLp (cellZeroExtend p) 2 volume := by
  exact (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr (Lp.memLp p)

theorem cell_zero_extend_mul (p : CellL2) (g : ℝ → ℝ) :
    (fun x => cellZeroExtend p x*g x)=
      (Ioc (0:ℝ) 1).indicator (fun x => p x*g x) := by
  funext x
  by_cases hx : x ∈ Ioc (0:ℝ) 1
  · simp [cellZeroExtend,hx]
  · simp [cellZeroExtend,hx]

theorem cell_zero_extend_integrable_test (p : CellL2) (g : C(ℝ,ℝ)) :
    Integrable (fun x => cellZeroExtend p x*g x) volume := by
  rw [cell_zero_extend_mul,integrable_indicator_iff measurableSet_Ioc]
  have H := L2.integrable_inner (𝕜 := ℝ) p (cellRestrict g)
  apply H.congr
  filter_upwards [cell_restrict_ae g] with x hx
  simp only [hx,Real.inner_apply]

theorem cell_zero_extend_integral (p : CellL2) (g : ℝ → ℝ) :
    (∫ x, cellZeroExtend p x*g x)=∫ x in (0:ℝ)..1,p x*g x := by
  rw [cell_zero_extend_mul,integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

/-- Transfer into any containing mother domain. No artificial boundary atom
is dropped: the equality follows from the actual support of zero extension. -/
theorem cell_zero_extend_mother_integral (p : CellL2) (g : ℝ → ℝ)
    (Ω : Set ℝ) (hΩ : Ioc (0:ℝ) 1 ⊆ Ω) :
    (∫ x in Ω,cellZeroExtend p x*g x)=∫ x in (0:ℝ)..1,p x*g x := by
  rw [cell_zero_extend_mul,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr hΩ,intervalIntegral.integral_of_le zero_le_one]

theorem zero_trace_derivative_on_mother {p dp : CellL2}
    (h : CellZeroTraceDerivative p dp) (g dg : C(ℝ,ℝ))
    (hd : ∀ x, HasDerivAt g (dg x) x) (Ω : Set ℝ) (hΩ : Ioc (0:ℝ) 1 ⊆ Ω) :
    (∫ x in Ω,cellZeroExtend p x*dg x)=
      -(∫ x in Ω,cellZeroExtend dp x*g x) := by
  rw [cell_zero_extend_mother_integral p dg Ω hΩ,
    cell_zero_extend_mother_integral dp g Ω hΩ]
  exact zero_trace_derivative_integral h g dg hd

/-- Two genuine weak derivatives after zero extension. In particular there
are neither δ nor δ' terms in the second derivative of the extended path.
This assertion deliberately makes no claim about its fourth derivative. -/
theorem zero_trace_jet_on_mother {p dp ddp : CellL2}
    (h : CellZeroTraceJet p dp ddp) (g dg ddg : C(ℝ,ℝ))
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : ∀ x, HasDerivAt dg (ddg x) x)
    (Ω : Set ℝ) (hΩ : Ioc (0:ℝ) 1 ⊆ Ω) :
    (∫ x in Ω,cellZeroExtend p x*ddg x)=
      ∫ x in Ω,cellZeroExtend ddp x*g x := by
  rw [zero_trace_derivative_on_mother h.1 dg ddg hdg Ω hΩ,
    zero_trace_derivative_on_mother h.2 g dg hg Ω hΩ,neg_neg]

variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}

/-- Usable child-to-mother spatial certificate for the same actual W:
cut off first, then extend by zero, with the full second product derivative.
The mother test need not vanish at either child endpoint. -/
theorem clamped_curvature_cutoff_on_mother
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∀ᵐ r ∂timeMeasure T, ∀ q dq ddq g dg ddg : C(ℝ,ℝ),
      (∀ x, HasDerivAt q (dq x) x) → (∀ x, HasDerivAt dq (ddq x) x) →
      (∀ x, HasDerivAt g (dg x) x) → (∀ x, HasDerivAt dg (ddg x) x) →
      ∀ Ω : Set ℝ, Ioc (0:ℝ) 1 ⊆ Ω →
      let p := W.path (projIcc 0 T.val T.property r)
      let dp := cellVolterra (W.curvature r)
      (∫ x in Ω,cellZeroExtend (cellMulC q p) x*ddg x)=
        ∫ x in Ω,cellZeroExtend (cellMulC q (W.curvature r)+
          (2:ℝ) • cellMulC dq dp+cellMulC ddq p) x*g x := by
  filter_upwards [clamped_curvature_cutoff_jet W] with r hr
  intro q dq ddq g dg ddg hq hdq hg hdg Ω hΩ
  exact zero_trace_jet_on_mother (hr q dq ddq hq hdq) g dg ddg hg hdg Ω hΩ

end KS.Stability
