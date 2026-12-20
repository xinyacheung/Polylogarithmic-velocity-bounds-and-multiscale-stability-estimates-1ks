import KS.Stability.Localization.FourthToSquare
open MeasureTheory Filter
open scoped Topology
namespace KS.Stability
/-- Fourth powers of the actual sequence on the receiving box are
controlled by its own strong error and the limit's fourth mass. -/
theorem local_strong_fourth_mass_price {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (u w : Z→ℝ) (um : AEStronglyMeasurable u μ)
    (wi : Integrable (fun z => (w z)^4) μ) (ei : Integrable (fun z => (u z-w z)^4) μ) :
    Integrable (fun z => (u z)^4) μ ∧ (∫ z,(u z)^4 ∂μ)≤8*((∫ z,(w z)^4 ∂μ)+∫ z,(u z-w z)^4 ∂μ) := by
  let g := fun z => 8*((w z)^4+(u z-w z)^4)
  have ig : Integrable g μ := (wi.add ei).const_mul 8
  have bound (z : Z) : (u z)^4≤g z := by
    let a := w z
    let b := u z-w z
    have H : (a+b)^4≤8*(a^4+b^4) := by nlinarith only [sq_nonneg ((a-b)*(a+b)),sq_nonneg ((a-b)^2)]
    convert H using 1; dsimp only [g,a,b]; ring
  have iu : Integrable (fun z => (u z)^4) μ := ig.mono' (um.pow 4) (Eventually.of_forall fun z => by
    change |(u z)^4|≤g z
    rw [abs_of_nonneg (by positivity)]
    exact bound z)
  refine ⟨iu,(integral_mono iu ig bound).trans_eq ?_⟩
  dsimp only [g]
  rw [integral_const_mul,integral_add wi ei]
end KS.Stability
