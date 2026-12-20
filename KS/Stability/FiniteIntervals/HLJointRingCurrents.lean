import KS.Stability.FiniteIntervals.HLLockedCurrentPrice
import KS.Stability.FiniteIntervals.HLActualCapCut
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Uniform pricing of both simultaneous cutoff currents on the true
square. The cutoff constant is selected before the contact and all scales. -/
theorem finite_HL_joint_ring_currents :
    ∃ K : ℝ, 0≤K ∧ ∀ {t y w temp drop c M : ℝ}, 0<w → w≤1 → 0<temp → 0<c → 0≤M →
    ∀ (F ψ f g : ℝ → ℝ → ℝ),
    let χ := hLCut t y w
    let A := ∫ s in (t-3*w)..(t+3*w),∫ z in (y-3*w)..(y+3*w),finiteProtectedHLGibbsWeight ψ F χ temp s z
    let R := ∫ s in (t-3*w)..(t+3*w),∫ z in (y-3*w)..(y+3*w),Real.exp ((ψ s z-F s z)/temp)*
      (deriv (fun v => χ v z) s*f s z+deriv (χ s) z*g s z)
    c*temp^2≤A → 4*temp*Real.log (1/temp)≤drop →
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w),
      deriv (fun v => χ v z) s≠0 ∨ deriv (χ s) z≠0 →
      ψ s z-F s z≤-drop ∧ |f s z|+|g s z|≤M) →
    |R|/A≤(36*(K*M)/c)*temp^2 := by
  obtain ⟨K,k,C⟩ := HL_cut_derivatives
  refine ⟨K,k,?_⟩
  intro t y w temp drop c M hw w₁ hp hc hM F ψ f g χ A R mass floor data
  let J := fun s z => deriv (fun v => χ v z) s*f s z+deriv (χ s) z*g s z
  apply finite_HL_locked_current_price hw w₁ hp hc (mul_nonneg k hM) F ψ χ J floor mass
  intro s hs z hz nz
  have act : deriv (fun v => χ v z) s≠0 ∨ deriv (χ s) z≠0 := by
    by_contra! h
    exact nz (by dsimp only [J]; rw [h.1,h.2]; ring)
  obtain ⟨neg,bd⟩ := data s hs z hz act
  obtain ⟨_,_,T,X,bt,bx,_⟩ := C hw t y s z
  refine ⟨neg,?_⟩
  dsimp only [J,χ]; rw [T.deriv,X.deriv]
  apply (abs_add_le ..).trans
  rw [abs_mul _ (f s z),abs_mul _ (g s z)]
  have H := add_le_add (mul_le_mul_of_nonneg_right bt (abs_nonneg (f s z))) (mul_le_mul_of_nonneg_right bx (abs_nonneg (g s z)))
  rw [←mul_add] at H
  exact H.trans ((mul_le_mul_of_nonneg_left bd (div_nonneg k hw.le)).trans_eq (show (K/w)*M=K*M/w by ring))
end KS.Stability


