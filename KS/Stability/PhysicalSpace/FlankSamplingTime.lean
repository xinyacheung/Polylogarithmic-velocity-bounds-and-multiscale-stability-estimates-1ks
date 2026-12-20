import KS.Stability.PhysicalSpace.LinearizedHeightPhysicalCoefficient
import KS.GlobalExistenceUniqueness

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal Topology

namespace KS.Stability

/-- The actual L² slope field in W34 represents the physical real
velocity, with the half-height normalization restored. -/
theorem physicalKSHeightSlope_eq_twice_global_ae (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {t : ℝ} (ht : 0 < t) :
    let V := h1D1 (globalHeightTimeExtend φ hφ t)
    ∀ᵐ x ∂volume, physicalKSHeightSlope φ hφ t x = 2*(V x).re ∧ (V x).im = 0 := by
  dsimp only
  let s : ℝ≥0 := ⟨t,ht.le⟩
  let u := initialTime (0 : ℝ≥0)
  have he : timeNNReal u = 0 := Subtype.ext rfl
  have hp : 0 < s+timeNNReal u := by rw [he,add_zero]; exact ht
  have H := physicalKSHeightSlope_eq_twice_shifted_ae φ hφ s 0 u hp
  have hI := (star_eq_self_iff_ae_im_eq_zero _).mp (real_shiftedKSHeightSlope φ hφ s 0 u)
  have hu : shiftedKSHeightSlope φ hφ s 0 u = h1D1 (globalHeightTimeExtend φ hφ t) := by
    change h1D1 (globalHeight φ hφ (s+timeNNReal u)) = _
    rw [he,add_zero,globalHeightTimeExtend_of_nonneg φ hφ t ht.le]
  have hst : ((s+timeNNReal u : ℝ≥0) : ℝ) = t := by rw [he,add_zero]; rfl
  rw [hst,hu] at H
  rw [hu] at hI
  filter_upwards [H,hI] with x hx hy
  exact ⟨hx,hy⟩

private theorem tested_h1D1 (ψ : Schwartz) (F : H1) :
    schwartzTestL2 ψ (h1D1 F) = -schwartzTestL2 (SchwartzMap.derivCLM ℂ ℂ ψ) (h1ToL2 F) := by
  simp only [schwartzTestL2_apply_distribution,h1D1_toDistribution,distribution_lineDerivOne_apply]

private theorem schwartzLinear_commutes_deriv (ψ : Schwartz) :
    SchwartzMap.derivCLM ℂ ℂ (schwartzLinear 0 ψ) = schwartzLinear 0 (SchwartzMap.derivCLM ℂ ℂ ψ) := by
  have h (n : ℕ) :
      SchwartzMap.derivCLM ℂ ℂ (schwartzDerivative n ψ) =
        schwartzDerivative n (SchwartzMap.derivCLM ℂ ℂ ψ) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ (schwartzDerivative n ψ)) =
        SchwartzMap.derivCLM ℂ ℂ (schwartzDerivative n (SchwartzMap.derivCLM ℂ ℂ ψ))
      rw [ih]
  simp only [schwartzLinear,map_sub,map_smul,h]

private theorem physical_slope_pair_integrable (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (ψ : Schwartz) {r : ℝ} (hr : 0 < r) :
    let u := h1D1 (globalHeightTimeExtend φ hφ r)
    let U := physicalKSHeightSlope φ hφ r
    Integrable (fun x => (ψ x).re*U x) ∧
      (∫ x, (ψ x).re*U x) = 2*(schwartzTestL2 ψ u).re := by
  let u := h1D1 (globalHeightTimeExtend φ hφ r)
  let U := physicalKSHeightSlope φ hφ r
  have hI := integrable_schwartz_mul_L2 ψ u
  have he : (fun x => 2*(ψ x*u x).re) =ᵐ[volume] fun x => (ψ x).re*U x := by
    filter_upwards [physicalKSHeightSlope_eq_twice_global_ae φ hφ hr] with x hx
    change U x = 2*(u x).re ∧ (u x).im = 0 at hx
    rw [Complex.mul_re,hx.1,hx.2]
    ring
  have hi : Integrable (fun x => 2*(ψ x*u x).re) := (hI.re).const_mul 2
  refine ⟨hi.congr he,?_⟩
  rw [← integral_congr_ae he,integral_const_mul,schwartzTestL2_apply]
  congr 1
  exact integral_re hI

private theorem physical_slope_square_pair_integrable (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (ψ : Schwartz) {r : ℝ} (hr : 0 < r) :
    let u := h1D1 (globalHeightTimeExtend φ hφ r)
    let U := physicalKSHeightSlope φ hφ r
    Integrable (fun x => (ψ x).re*(U x)^2) ∧
      (∫ x, (ψ x).re*(U x)^2) = 4*(schwartzTestL1 ψ (productL1 u u)).re := by
  let u := h1D1 (globalHeightTimeExtend φ hφ r)
  let U := physicalKSHeightSlope φ hφ r
  have hI := integrable_schwartz_mul_L1 ψ (productL1 u u)
  have he : (fun x => 4*(ψ x*productL1 u u x).re) =ᵐ[volume] fun x => (ψ x).re*(U x)^2 := by
    filter_upwards [physicalKSHeightSlope_eq_twice_global_ae φ hφ hr,coeFn_productL1 u u] with x hx hy
    change U x = 2*(u x).re ∧ (u x).im = 0 at hx
    rw [hy,Complex.mul_re,Complex.mul_re,Complex.mul_im,hx.1,hx.2]
    ring
  have hi : Integrable (fun x => 4*(ψ x*productL1 u u x).re) := (hI.re).const_mul 4
  refine ⟨hi.congr he,?_⟩
  rw [← integral_congr_ae he,integral_const_mul,schwartzTestL1_apply]
  congr 1
  exact integral_re hI

set_option maxHeartbeats 1700000 in
/-- Actual KS evolution seen by any fixed flank test. Every spatial
derivative falls on the kernel, including the derivative of the flux.
The formula uses the physical velocity and its true quadratic flux. -/
theorem hasDerivAt_physicalKSHeightSlope_test (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (ψ : Schwartz) {t : ℝ} (ht : 0 < t) :
    let U := physicalKSHeightSlope φ hφ
    HasDerivAt (fun r => ∫ x, (ψ x).re*U r x)
      ((∫ x, ((schwartzLinear 0 ψ) x).re*U t x) +
        (∫ x, ((SchwartzMap.derivCLM ℂ ℂ ψ) x).re*(U t x)^2)/2) t := by
  dsimp only
  let T : ℝ≥0 := ⟨t+1,by positivity⟩
  let H := globalHeightRestriction T (globalHeight φ hφ)
  let ψ' := SchwartzMap.derivCLM ℂ ℂ ψ
  let U := physicalKSHeightSlope φ hφ
  let V := h1D1 (globalHeightTimeExtend φ hφ t)
  have htI : t ∈ Ioo 0 (T : ℝ) := ⟨ht,lt_add_one _⟩
  have Hder := (hasDerivAt_globalHeightWeakTestValue φ hφ T ψ' t htI).neg
  have Hreal := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t Hder).const_mul 2
  have hEq : (fun r => ∫ x, (ψ x).re*U r x) =ᶠ[𝓝 t]
      fun r => 2*(-heightWeakTestValue T H ψ' r).re := by
    filter_upwards [Ioo_mem_nhds htI.1 htI.2] with r hr
    have Hrepr := (physical_slope_pair_integrable φ hφ ψ hr.1).2
    let u : TimeInterval T := ⟨r,⟨hr.1.le,hr.2.le⟩⟩
    have hU : globalHeightTimeExtend φ hφ r = H u := by
      exact globalHeightTimeExtend_of_nonneg φ hφ r hr.1.le
    rw [Hrepr,hU,tested_h1D1]
    have huv : heightWeakTestValue T H ψ' r = schwartzTestL2 ψ' (h1ToL2 (H u)) :=
      heightWeakTestValue_at T H ψ' u
    rw [huv]
  have hv := Hreal.congr_of_eventuallyEq hEq
  let u : TimeInterval T := ⟨t,⟨ht.le,htI.2.le⟩⟩
  have hu : globalHeightTimeExtend φ hφ t = H u :=
    globalHeightTimeExtend_of_nonneg φ hφ t ht.le
  have hR : heightWeakTestRHS T H ψ' t =
      schwartzTestL2 (schwartzLinear 0 ψ') (h1ToL2 (globalHeightTimeExtend φ hφ t)) -
      schwartzTestL1 ψ' (productL1 V V) := by
    dsimp only [V]
    rw [hu]
    exact heightWeakTestRHS_at T H ψ' u
  have hd : -schwartzTestL2 (schwartzLinear 0 ψ') (h1ToL2 (globalHeightTimeExtend φ hφ t)) =
      schwartzTestL2 (schwartzLinear 0 ψ) V := by
    rw [tested_h1D1,schwartzLinear_commutes_deriv]
  have hL := (physical_slope_pair_integrable φ hφ (schwartzLinear 0 ψ) ht).2
  have hF := (physical_slope_square_pair_integrable φ hφ ψ' ht).2
  convert hv using 1
  change _ = 2*(-heightWeakTestRHS T H ψ' t).re
  change (∫ x, ((schwartzLinear 0 ψ) x).re*U t x) + (∫ x, (ψ' x).re*(U t x)^2)/2 =
    2*(-heightWeakTestRHS T H ψ' t).re
  rw [hL,hF,hR,neg_sub,sub_eq_add_neg,hd,Complex.add_re]
  change 2*(schwartzTestL2 (schwartzLinear 0 ψ) V).re +
    4*(schwartzTestL1 ψ' (productL1 V V)).re/2 =
    2*((schwartzTestL1 ψ' (productL1 V V)).re+(schwartzTestL2 (schwartzLinear 0 ψ) V).re)
  ring


end KS.Stability