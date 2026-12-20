import KS.Stability.Clamped.DaviesTruePropagation
import KS.Stability.PhysicalSpace.L2Restart

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal
namespace KS.Stability

/-- Genuine L²-to-L² off-diagonal estimate, including sharp source data.
Both the time amplification and the spatial separation retain their scales. -/
theorem davies_physical_cells (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (t : TimeInterval T) (k Q : ℝ) (hk : 1 ≤ k) (hQ₀ : 0 ≤ Q)
    (hM : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+t), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3)
    (hQ : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+t), ∀ x, |deriv (physicalKSHeightSlope φ hφ r) x| ≤ Q*k^4)
    (o W : ℝ) (hW : 0 < W) (i j : ℤ) (hne : i ≠ j) (f : realL2Space) :
    let S := fun n : ℤ => Ico (o+(n : ℝ)*W) (o+((n : ℝ)+1)*W)
    (∀ᵐ x ∂volume, x ∉ S j → f.val x = 0) →
      ‖blockProjection (S i) measurableSet_Ico (windowU φ hφ s T hs f t)‖ ≤
        (Real.sqrt 2 * Real.exp (((53+Q)*k^4*(t : ℝ)-k*W*(((i-j).natAbs : ℝ)-1))/2))*‖f‖ := by
  intro S hf
  let d := k*W*(((i-j).natAbs : ℝ)-1)
  let D := Real.exp (((53+Q)*k^4/2)*(t : ℝ))
  obtain ⟨m,z,hm,hl,hr⟩ := davies_cell_geometry o W k hW (zero_lt_one.trans_le hk) i j hne
  let w := daviesWeight m z
  let ψ := fun x => (Real.sqrt (w x) : ℂ)
  obtain ⟨hψ,hbounds⟩ := davies_sqrt_weight m z
  let U := windowU φ hφ s T hs
  have hm₄ : m^4 = k^4 := by rw [← hm,show (4 : ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
  have H (a : HeightData) :
      ‖weightMul ψ hψ (U (realHeightTrace a) t)‖ ≤ D*‖weightMul ψ hψ (h1ToL2 a.val)‖ := by
    let P := chosenFlow φ hφ s T a
    have hP := chosenFlow_spec φ hφ s T a
    have HA := davies_true_propagation φ hφ s T hs a P hP t m z Q (hm ▸ hk) hQ₀
      (by rw [hm]; exact hM) (by rw [hm]; exact hQ)
    change ‖weightMul ψ hψ (windowU φ hφ s T hs (realHeightTrace a) t)‖ ≤ _
    rw [windowU_agrees _ _ _ _ _ a P hP]
    dsimp only at HA
    simpa only [hm₄] using HA
  have H' := weighted_cell_decay U t ψ hψ D (Real.sqrt 2) (Real.exp (-d/2))
    (Real.exp_pos _).le (Real.sqrt_nonneg _) H (S i) (S j) measurableSet_Ico
    (.of_forall fun x hx => (hbounds x).1 (hl x hx))
    (.of_forall fun x hx => (hbounds x).2 d (hr x hx)) f hf
  dsimp only [D,d] at H'
  rw [mul_assoc (Real.sqrt 2),← Real.exp_add] at H'
  convert H' using 1; ring_nf

end KS.Stability
