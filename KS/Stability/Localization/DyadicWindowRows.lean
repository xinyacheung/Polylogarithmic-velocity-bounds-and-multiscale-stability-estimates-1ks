import KS.Stability.Estimates.GeometricSchur
import Mathlib.MeasureTheory.Function.L2Space
open Set MeasureTheory
open scoped BigOperators
namespace KS.Stability
/-- Uniform Gram rows for actual measurable windows. Width may vary by
a fixed factor in each scale and the windows need not share a center. -/
theorem local_dyadic_window_rows (base A : ℝ) (hl : 1<base) (hA : 0≤A)
    (I : ℤ → Set ℝ) (hm : ∀ i, MeasurableSet (I i)) (hf : ∀ i, volume (I i)≠⊤)
    (width : ∀ i,volume.real (I i)≤A*(base^i)^2) :
    let q := base⁻¹
    let g := fun i : ℤ => (base^i)⁻¹ • (indicatorConstLp 2 (hm i) (hf i) (1:ℝ) : Lp ℝ 2 volume)
    ∀ i (s : Finset ℤ), ∑ j∈s,|inner ℝ (g i) (g j)|≤A*((1-q)⁻¹+(1-q)⁻¹*q) := by
  intro q g
  have lp : 0<base := zero_lt_one.trans hl
  have qp : 0≤q := inv_nonneg.mpr lp.le
  have q₁ : q<1 := (inv_lt_one₀ lp).mpr hl
  have ordered (i j : ℤ) (le : i≤j) : |inner ℝ (g i) (g j)|≤A*q^(i-j).natAbs := by
    have H := (measureReal_mono (μ:=volume) (inter_subset_left : I i ∩ I j ⊆ I i) (hf i)).trans (width i)
    have ip := zpow_pos lp i
    have jp := zpow_pos lp j
    have formula : inner ℝ (g i) (g j)=(base^i)⁻¹*((base^j)⁻¹*volume.real (I i∩I j)) := by
      dsimp only [g]; rw [real_inner_smul_left,real_inner_smul_right,
        MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp (hm i) (hm j) (hf i) (hf j)]; simp
    rw [formula,abs_of_nonneg (by positivity)]
    calc _ ≤ (base^i)⁻¹*((base^j)⁻¹*(A*(base^i)^2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr jp.le)) (inv_nonneg.mpr ip.le)
         _ = A*(base^(i-j)) := by rw [zpow_sub₀ lp.ne']; field_simp [ip.ne',jp.ne']
         _ = _ := by
           have h : i-j= -((i-j).natAbs:ℤ) := by omega
           conv_lhs => rw [h,zpow_neg,zpow_natCast]
           rw [inv_pow]
  apply (geometric_schur_clocks _ A q hA qp q₁ ?_).1
  intro i j
  rcases le_total i j with ij|ji
  · exact ordered i j ij
  · rw [real_inner_comm (g j) (g i),show (i-j).natAbs=(j-i).natAbs by omega]
    exact ordered j i ji
end KS.Stability


