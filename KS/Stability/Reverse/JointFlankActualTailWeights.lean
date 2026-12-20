import KS.Stability.Reverse.JointFlankMomentWeights
import KS.Stability.Reverse.JointFlankCoreSlopes
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Turn matched normalized background jets and the actual sampling drift
into physical reference weights at the same decaying scale. -/
theorem reverse_joint_flank_actual_tail_weights {r₀ r₁ : ℝ} (h₀ : 0≤r₀) (h₁ : r₀<r₁)
    (hPos : 0<1-3*r₁^4/20) (B T : ℝ) (hB : 1≤B) (hT : 0≤T) :
    ∃ C : ℝ,0≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (r : ℝ) (hr : 0<r) {K : ℝ},0<K → ∀ {t : ℝ},0<t →
      ∀ (x k ε τ : ℝ),0<k → 0≤ε → ε≤1 → 0≤τ → τ≤T →
      let U := physicalKSHeightSlope φ hφ t
      let m := physicalTwoFlankCenter φ hφ r hr t
      let a := physicalTwoFlankAmplitude φ hφ r hr K t
      let v := fun y => (U y-m y)/a y
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
      |v x|≤2*B →
      (∀ n,1≤n → n≤4 → |iteratedDeriv n U x/a x|≤B*k^n) →
      (∀ n,1≤n → n≤4 → |iteratedDeriv n m x/a x|≤B*ε*k^n) →
      (∀ n,1≤n → n≤4 → |iteratedDeriv n a x/a x|≤ε*k^n) →
      (∀ n,1≤n → n≤2 → |iteratedDeriv n U x/a x|≤B*k^n*τ) →
      let S := deriv (fun y => -(Real.log (w y))/2)
      146*(S x)^4+36*(deriv S x)^2≤C*k^4*(τ+ε)^2 ∧ 72*(S x)^2≤C*k^2*(τ+ε)^2 := by
  let L : ℝ := (2*(16*17^3)+1)*B
  have Bp := zero_le_one.trans hB
  have Lp : 0≤L := by dsimp [L]; positivity
  have BL : B≤L := by dsimp [L]; nlinarith only [Bp]
  obtain ⟨C,c₀,F⟩ := reverse_joint_flank_moment_weights h₀ h₁ hPos (mul_nonneg Lp (add_nonneg hT zero_le_one))
  refine ⟨C*L^2,mul_nonneg c₀ (sq_nonneg _),?_⟩
  intro φ hφ r hr K hK t ht x k ε τ hk he he₁ tp tT U m a v w hv hu hm ha tail S
  have J := physicalTwoFlank_normalizedSpatial_frozen_budget φ hφ r hr hK ht x k B ε hk hB he he₁ hv hu hm ha
  let kl := physicalFlankKernel r hr.ne'
  let kr := physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')
  have left := (physicalKSFlankSample_spatial_jets φ hφ kl (physicalFlankKernel_spec r hr.ne').1 ht 0).1
  have right := (physicalKSFlankSample_spatial_jets φ hφ kr (physicalFlankKernel_spec (-r) (neg_ne_zero.mpr hr.ne')).1 ht 0).1
  have cm : ContDiff ℝ (⊤ : ℕ∞) m := (left.add right).div_const 2
  have cb : ContDiff ℝ (⊤ : ℕ∞) (physicalTwoFlankHalfJump φ hφ r hr t) := (left.sub right).div_const 2
  have ca : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_const.mul (flankAmplitudeFloor_contDiff.comp (cb.div_const K))
  have cv : ContDiff ℝ 2 v := (((physicalKSHeightSlope_space_contDiff_four φ hφ ht).of_le (by decide : (2:ℕ∞ω)≤4)).sub (cm.of_le (by simp))).div
    (ca.of_le (by simp)) (fun y => (hK.trans_le (physicalTwoFlankAmplitude_ge φ hφ r hr hK t y)).ne')
  have bounds (n : ℕ) (n₁ : 1≤n) (n₂ : n≤2) : |iteratedDeriv n v x|≤k^n*(L*(τ+ε)) := by
    have d := (J n n₁ (by omega)).2.2
    change |iteratedDeriv n v x-iteratedDeriv n U x/a x|≤L*ε*k^n at d
    have e := tail n n₁ n₂
    have D := abs_add_le (iteratedDeriv n v x-iteratedDeriv n U x/a x) (iteratedDeriv n U x/a x)
    rw [sub_add_cancel] at D
    nlinarith only [D,d,e,mul_le_mul_of_nonneg_right BL (mul_nonneg (pow_nonneg hk.le n) tp)]
  have L₁ : |deriv v x|≤k*(L*(τ+ε)) := by simpa only [iteratedDeriv_one,pow_one] using bounds 1 (by decide) (by decide)
  have L₂ : |deriv (deriv v) x|≤k^2*(L*(τ+ε)) := by
    have h := bounds 2 (by decide) (by decide)
    rwa [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one] at h
  have M := F v cv x k (L*(τ+ε)) hk.le (mul_nonneg Lp (add_nonneg tp he))
    (mul_le_mul_of_nonneg_left (add_le_add tT he₁) Lp) L₁ L₂
  change 146*(S x)^4+36*(deriv S x)^2≤C*k^4*(L*(τ+ε))^2 ∧ 72*(S x)^2≤C*k^2*(L*(τ+ε))^2 at M
  constructor <;> linarith only [M.1,M.2]
end KS.Stability
