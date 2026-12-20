import KS.Stability.PhysicalSpace.FlankNormalizedSpatialJets
import KS.Stability.Flanks.FlankTriangularJetBudget

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology BigOperators

namespace KS.Stability

/-- Apply the small-parameter jet recurrence to the actual normalizer
at a physical observation point. Every estimate is in the common
frequency k and the same sampled amplitude a(x). -/
theorem physicalTwoFlank_normalizedSpatial_jet_budget (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) {t : ℝ} (ht : 0 < t)
    (x k B ε : ℝ) (hk : 0 < k) (hB : 0 ≤ B) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    let U := physicalKSHeightSlope φ hφ t
    let m := physicalTwoFlankCenter φ hφ r hr t
    let a := physicalTwoFlankAmplitude φ hφ r hr K t
    let v := fun y => (U y-m y)/a y
    |v x| ≤ B →
    (∀ n, 0 < n → n ≤ 4 → |iteratedDeriv n U x-iteratedDeriv n m x| ≤ B*(a x*k^n)) →
    (∀ n, 0 < n → n ≤ 4 → |iteratedDeriv n a x| ≤ ε*(a x*k^n)) →
    ∀ n, 0 < n → n ≤ 4 →
      |iteratedDeriv n v x-(iteratedDeriv n U x-iteratedDeriv n m x)/a x|
        ≤ 16*17^(n-1)*B*ε*k^n := by
  dsimp only
  intro hv hj ha n hn0 hn4
  let U := physicalKSHeightSlope φ hφ t
  let m := physicalTwoFlankCenter φ hφ r hr t
  let a := physicalTwoFlankAmplitude φ hφ r hr K t
  let v := fun y => (U y-m y)/a y
  let V := fun j => iteratedDeriv j v x/k^j
  let J := fun j => (iteratedDeriv j U x-iteratedDeriv j m x)/(a x*k^j)
  let A := fun j => iteratedDeriv j a x/(a x*k^j)
  have ha0 : 0 < a x := lt_of_lt_of_le hK (physicalTwoFlankAmplitude_ge φ hφ r hr hK t x)
  have hV₀ : |V 0| ≤ B := by simpa only [V,iteratedDeriv_zero,pow_zero,div_one,v,U,m,a] using hv
  have hJ (i : ℕ) (hi₀ : 0 < i) (hi : i ≤ 4) : |J i| ≤ B := by
    dsimp only [J]
    rw [abs_div,abs_of_pos (by positivity : 0 < a x*k^i)]
    exact (div_le_iff₀ (by positivity : 0 < a x*k^i)).mpr (hj i hi₀ hi)
  have hA (i : ℕ) (hi₀ : 0 < i) (hi : i ≤ 4) : |A i| ≤ ε := by
    dsimp only [A]
    rw [abs_div,abs_of_pos (by positivity : 0 < a x*k^i)]
    exact (div_le_iff₀ (by positivity : 0 < a x*k^i)).mpr (ha i hi₀ hi)
  have hrec (i : ℕ) (_ : 0 < i) (hi : i ≤ 4) :
      V i = J i-∑ j ∈ Finset.range i, i.choose j*V j*A (i-j) := by
    have H := physicalTwoFlank_normalizedSpatial_jet_difference φ hφ r hr hK ht x i hi
    change iteratedDeriv i v x-iteratedDeriv i U x/a x =
      (-iteratedDeriv i m x-∑ j ∈ Finset.range i, i.choose j*iteratedDeriv j v x*
        iteratedDeriv (i-j) a x)/a x at H
    have eq : iteratedDeriv i v x =
        (iteratedDeriv i U x-iteratedDeriv i m x)/a x -
        (∑ j ∈ Finset.range i, i.choose j*iteratedDeriv j v x*iteratedDeriv (i-j) a x)/a x := by
      linear_combination H
    dsimp only [V]
    rw [eq,sub_div,div_div,div_div]
    refine congrArg ((J i) - ·) ?_
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [V,A]
    have hpow : k^j*k^(i-j) = k^i := by rw [← pow_add,Nat.add_sub_of_le (Finset.mem_range.mp hj).le]
    calc
      _ = (i.choose j : ℝ)*iteratedDeriv j v x*iteratedDeriv (i-j) a x/
          (a x*(k^j*k^(i-j))) := by rw [hpow]
      _ = _ := by field_simp [hk.ne',ha0.ne']
  have H := (four_jet_triangular_budget V J A B ε hB hε hε₁ hV₀ hJ hA hrec n hn4).2
  rw [ite_eq_right hn0.ne'] at H
  dsimp only [V,J] at H
  rw [← div_div,← sub_div,abs_div,abs_of_pos (pow_pos hk _)] at H
  exact (div_le_iff₀ (pow_pos hk _)).mp H


end KS.Stability
