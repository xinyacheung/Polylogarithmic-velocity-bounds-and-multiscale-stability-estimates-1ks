import KS.Stability.Estimates.TerminalParentContactBump
import Mathlib.Analysis.Calculus.Deriv.Pow
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace KS.Stability

/-- A parabolic lower contact can be strictified using a smooth
quadratic correction with zero first jets at the same contact. -/
theorem actual_terminal_strict_contact (z₀ : ℝ × ℝ) (R α V P : ℝ) (ap : 0<α)
    (F ψ : ℝ × ℝ → ℝ)
    (touch : ψ z₀=F z₀) (low : ∀ z∈closedBall z₀ R,ψ z≤F z)
    (dt : HasDerivAt (fun t => ψ (t,z₀.2)) V z₀.1)
    (dx : HasDerivAt (fun x => ψ (z₀.1,x)) P z₀.2) :
    let ψ' := fun z : ℝ × ℝ => ψ z-α*((z.1-z₀.1)^2+(z.2-z₀.2)^2)
    ψ' z₀=F z₀ ∧
    HasDerivAt (fun t => ψ' (t,z₀.2)) V z₀.1 ∧ HasDerivAt (fun x => ψ' (z₀.1,x)) P z₀.2 ∧
    ∀ z∈closedBall z₀ R,ψ' z-F z≤ -α*(dist z z₀)^2 := by
  intro ψ'
  have quad (v : ℝ) : HasDerivAt (fun z : ℝ => α*(z-v)^2) 0 v := by
    simpa using (((hasDerivAt_id v).sub_const v).fun_pow 2).const_mul α
  have t : HasDerivAt (fun t => ψ' (t,z₀.2)) V z₀.1 := by
    simpa [ψ'] using dt.fun_sub (quad z₀.1)
  have x : HasDerivAt (fun x => ψ' (z₀.1,x)) P z₀.2 := by
    simpa [ψ'] using dx.fun_sub (quad z₀.2)
  refine ⟨by simp [ψ',touch],t,x,?_⟩
  intro z hz
  have dist : (dist z z₀)^2≤(z.1-z₀.1)^2+(z.2-z₀.2)^2 := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_def]
    split <;> rw [sq_abs] <;> nlinarith only [sq_nonneg (z.1-z₀.1),sq_nonneg (z.2-z₀.2)]
  have price := mul_le_mul_of_nonneg_left dist ap.le
  dsimp only [ψ']
  linarith only [low z hz,price]

/-- The derivative-support ring used in the Gibbs entropy test can be
chosen at the same contact after strictifying without changing its jets. -/
theorem actual_terminal_strict_contact_gibbs_cutoff (z₀ : ℝ × ℝ) (R α V P : ℝ)
    (rp : 0<R) (ap : 0<α) (F ψ : ℝ × ℝ → ℝ)
    (Fc : ContinuousAt F z₀) (ψc : ContinuousAt ψ z₀)
    (touch : ψ z₀=F z₀) (low : ∀ z∈closedBall z₀ R,ψ z≤F z)
    (dt : HasDerivAt (fun t => ψ (t,z₀.2)) V z₀.1)
    (dx : HasDerivAt (fun x => ψ (z₀.1,x)) P z₀.2) :
    let ψ' := fun z : ℝ × ℝ => ψ z-α*((z.1-z₀.1)^2+(z.2-z₀.2)^2)
    ψ' z₀=F z₀ ∧ HasDerivAt (fun t => ψ' (t,z₀.2)) V z₀.1 ∧
      HasDerivAt (fun x => ψ' (z₀.1,x)) P z₀.2 ∧
    ∃ (χ : ℝ × ℝ → ℝ) (r A : ℝ),0<r ∧ A<0 ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧
      tsupport χ⊆closedBall z₀ R ∧ (∀ z,0≤χ z) ∧
      (∀ z∈ball z₀ r,χ z=1 ∧ A≤ψ' z-F z) ∧
      (∀ z,fderiv ℝ χ z≠0 → ψ' z-F z≤A) := by
  intro ψ'
  obtain ⟨eq,a,b,strict⟩ := actual_terminal_strict_contact z₀ R α V P ap F ψ touch low dt dx
  have C : Continuous (fun z : ℝ × ℝ => α*((z.1-z₀.1)^2+(z.2-z₀.2)^2)) := by fun_prop
  refine ⟨eq,a,b,?_⟩
  exact actual_terminal_contact_bump z₀ R α rp ap (fun z => ψ' z-F z)
    ((ψc.sub C.continuousAt).sub Fc) (sub_eq_zero.mpr eq) strict

end KS.Stability
