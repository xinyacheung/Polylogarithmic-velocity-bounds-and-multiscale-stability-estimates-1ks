import KS.Stability.PhysicalSpace.FlankAmplitudeSpatialBudget
import KS.Stability.PhysicalSpace.FlankCenterSpatialBound
import KS.Stability.Estimates.ReferencePhysicalScales
import KS.Stability.PhysicalSpace.FlankJetComparison

open Set MeasureTheory SchwartzMap

namespace KS.Stability

/-- On the active portion of the actual flank weight, a natural jet cap
on the genuine KS background supplies the frozen-parameter comparison.
The flank constants are independent of the observation point and all
scales. The natural jet cap is kept as a background hypothesis. -/
theorem physicalTwoFlank_actual_frozen_jets (C_U R : ℝ) (hU₀ : 0 ≤ C_U) (hR₀ : 0 ≤ R) :
    ∃ B C : ℝ, 1 ≤ B ∧ 1 ≤ C ∧ ∀ (φ : H1)
      (hφ : star (h1ToL2 φ) = h1ToL2 φ) (M c d : ℝ) (hM : 1 ≤ M)
      (_hc : 0 ≤ c) (_hd : 0 ≤ d) (_hsmall : C*M^(-d) ≤ 1) {t : ℝ} (_ht : 0 < t) (x : ℝ),
      let r := M^(-1/3+d)
      let hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _
      let K := M^(1-c)
      let k := M^(1/3+c)
      let U := physicalKSHeightSlope φ hφ t
      let m := physicalTwoFlankCenter φ hφ r hr t
      let a := physicalTwoFlankAmplitude φ hφ r hr K t
      let v := fun y => (U y-m y)/a y
      (∀ y, r⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |U y| ≤ M) →
      (∀ y, (-r)⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |U y| ≤ M) →
      |v x| ≤ R →
      (∀ n, 1 ≤ n → n ≤ 4 → |iteratedDeriv n U x| ≤ C_U*M^(1+(n : ℝ)/3)) →
      ∀ n, 1 ≤ n → n ≤ 4 →
        |iteratedDeriv n v x| ≤ B*k^n ∧ |iteratedDeriv n U x/a x| ≤ B*k^n ∧
        |iteratedDeriv n v x-iteratedDeriv n U x/a x| ≤ B*(C*M^(-d))*k^n := by
  obtain ⟨C_a,hC_a,hamp⟩ := physicalTwoFlank_amplitude_spatial_budget
  let C := 1+C_a
  have hC : 1 ≤ C := by dsimp [C]; linarith
  let D := fun j => ∫ y, |(schwartzDerivative j unitFlankKernel y).re|
  have hD (j : ℕ) : 0 ≤ D j := integral_nonneg (fun _ => abs_nonneg _)
  let B₀ := 1+R+C_U+∑ j ∈ Finset.Icc 1 (4 : ℕ), D j
  have hs : 0 ≤ ∑ j ∈ Finset.Icc 1 (4 : ℕ), D j := Finset.sum_nonneg fun j _ => hD j
  have hB₀ : 1 ≤ B₀ := by dsimp [B₀]; linarith
  let B := (1+2*(16*17^3)+1)*B₀
  have hB : 1 ≤ B := by dsimp [B]; linarith
  refine ⟨B,C,hB,hC,?_⟩
  intro φ hφ M c d hM hc hd hsmall t ht x
  dsimp only
  intro hL hR hv hu n hn hn4
  let r := M^(-1/3+d)
  let hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _
  let K := M^(1-c)
  let k := M^(1/3+c)
  let ε₀ := M^(-d)
  let ε := C*ε₀
  let U := physicalKSHeightSlope φ hφ t
  let m := physicalTwoFlankCenter φ hφ r hr t
  let a := physicalTwoFlankAmplitude φ hφ r hr K t
  obtain ⟨hKM,hk,he₀,he₁,heq,_,_⟩ := reference_physical_scales M c d hM hc hd n hn
  have hK : 0 < K := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _
  have hKa : K ≤ a x := physicalTwoFlankAmplitude_ge φ hφ r hr hK t x
  have ha₀ : 0 < a x := hK.trans_le hKa
  have he : 0 ≤ ε := mul_nonneg (zero_le_one.trans hC) he₀.le
  have hve : |(U x-m x)/a x| ≤ 2*B₀ := hv.trans (by dsimp only [B₀]; linarith)
  have heK : ε₀ ≤ ε := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC he₀.le
  have aux (N S : ℝ) (i : ℕ) (hN₀ : 0 ≤ N) (hNS : N/(K*k^i) ≤ S) :
      N/a x ≤ S*k^i := by
    apply (div_le_iff₀ ha₀).mpr
    have hpos : 0 < K*k^i := by positivity
    have H := (div_le_iff₀ hpos).mp hNS
    have hS : 0 ≤ S := (div_nonneg hN₀ hpos.le).trans hNS
    calc
      N ≤ S*(K*k^i) := H
      _ = S*k^i*K := by ring
      _ ≤ S*k^i*a x := mul_le_mul_of_nonneg_left hKa (by positivity)
  have huw : ∀ i, 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x/a x| ≤ B₀*k^i := by
    intro i hi hi4
    have H := (reference_physical_scales M c d hM hc hd i hi).2.2.2.2.2.2
    have hN := aux _ _ i (Real.rpow_nonneg (zero_le_one.trans hM) _) H
    rw [abs_div,abs_of_pos ha₀]
    calc
      _ ≤ (C_U*M^(1+(i : ℝ)/3))/a x := div_le_div_of_nonneg_right (hu i hi hi4) ha₀.le
      _ ≤ C_U*(1*k^i) := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hN hU₀
      _ ≤ B₀*k^i  := by
        simp only [one_mul]
        exact mul_le_mul_of_nonneg_right
          (by dsimp [B₀]; linarith) (pow_nonneg hk.le _)
  have hmw : ∀ i, 1 ≤ i → i ≤ 4 → |iteratedDeriv i m x/a x| ≤ B₀*ε*k^i := by
    intro i hi hi4
    have H := (reference_physical_scales M c d hM hc hd i hi).2.2.2.2.2.1
    have hN := aux _ _ i (by positivity) H
    have hDi : D i ≤ B₀ := (Finset.single_le_sum (f := D) (fun j _ => hD j)
      (Finset.mem_Icc.mpr ⟨hi,hi4⟩)).trans (by dsimp [B₀]; linarith)
    rw [abs_div,abs_of_pos ha₀]
    calc
      _ ≤ (M*(r⁻¹)^i*D i)/a x := div_le_div_of_nonneg_right
        (physicalTwoFlank_center_spatial_bound φ hφ r hr ht x M hL hR i) ha₀.le
      _ = D i*((M*(r⁻¹)^i)/a x) := by ring
      _ ≤ D i*(ε₀*k^i) := mul_le_mul_of_nonneg_left hN (hD i)
      _ ≤ B₀*(ε*k^i) := mul_le_mul hDi (mul_le_mul_of_nonneg_right heK (pow_nonneg hk.le _))
        (by positivity) (zero_le_one.trans hB₀)
      _ = B₀*ε*k^i := by ring
  have haw : ∀ i, 1 ≤ i → i ≤ 4 → |iteratedDeriv i a x/a x| ≤ ε*k^i := by
    intro i hi hi4
    have H := hamp φ hφ r hr K M hK hKM ht x hL hR i hi hi4
    rw [abs_div,abs_of_pos ha₀]
    change M/K*r⁻¹ = k*ε₀ at heq
    have hp : ε₀^i ≤ ε₀ := by
      simpa only [pow_one] using pow_le_pow_of_le_one he₀.le he₁ hi
    calc
      _ ≤ C_a*(M/K*r⁻¹)^i := H
      _ = (C_a*ε₀^i)*k^i := by rw [heq,mul_pow]; ring
      _ ≤ ε*k^i := mul_le_mul_of_nonneg_right
        (mul_le_mul (by dsimp [C]; linarith) hp (by positivity) (zero_le_one.trans hC))
        (pow_nonneg hk.le _)
  have H := physicalTwoFlank_normalizedSpatial_frozen_budget φ hφ r hr hK ht x
    k B₀ ε hk hB₀ he hsmall hve huw hmw haw n hn hn4
  exact ⟨H.1,H.2.1,H.2.2.trans (by
    dsimp only [B]
    nlinarith only [show 0 ≤ B₀*ε*k^n by positivity])⟩


end KS.Stability
