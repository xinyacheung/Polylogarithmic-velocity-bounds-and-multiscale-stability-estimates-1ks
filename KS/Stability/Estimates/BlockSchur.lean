import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Compact
import KS.Stability.PhysicalSpace.ConjugationForm

open Set Filter
open scoped BigOperators Topology

namespace KS.Stability

/-- Finite input and receiver truncations, with independently chosen times for
all receivers. Row and column caps never depend on the truncation size. -/
theorem block_schur_fin {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (K : ι → κ → ℝ) (r v : ℝ) (hr : 0 ≤ r) (ha : κ → ℝ) (y : ι → ℝ)
    (hk : ∀ i j, 0 ≤ K i j) (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ ∑ j ∈ J, K i j*ha j)
    (hrow : ∀ i, ∑ j ∈ J, K i j ≤ r) (hcol : ∀ j, ∑ i ∈ I, K i j ≤ v) :
    (∑ i ∈ I, (y i)^2) ≤ (r*v)*(∑ j ∈ J, (ha j)^2) := by
  have H (i : ι) (hi : i ∈ I) : (y i)^2 ≤ r * ∑ j ∈ J, K i j*(ha j)^2 := by
    have H := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul J
      (r := fun j => K i j*ha j) (f := K i) (g := fun j => K i j*(ha j)^2)
      (fun j _ => hk i j) (fun j _ => mul_nonneg (hk i j) (sq_nonneg _))
      (fun j _ => le_of_eq (by ring))
    exact ((pow_le_pow_left₀ (hy i hi).1 (hy i hi).2 2).trans H).trans
      (mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun j _ => mul_nonneg (hk i j) (sq_nonneg _)))
  calc
    _ ≤ ∑ i ∈ I, r*(∑ j ∈ J, K i j*(ha j)^2) := Finset.sum_le_sum H
    _ = r*∑ j ∈ J, (∑ i ∈ I, K i j)*(ha j)^2 := by
      rw [← Finset.mul_sum,Finset.sum_comm]; simp only [Finset.sum_mul]
    _ ≤ r*∑ j ∈ J, v*(ha j)^2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hr
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Schur occupation on a whole time window. Input truncations converge only
at each receiver's own maximizing time. In particular no timewise swap of
a supremum with the spatial sum or uniform truncation assumption is needed. -/
theorem schur_window_occupation {ι κ τ X Y : Type*}
    [TopologicalSpace τ] [CompactSpace τ] [Nonempty τ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : ι → τ → X →L[ℝ] Y) (u : κ → X) (f : X) (hu : HasSum u f)
    (h₂ : Summable (fun j => ‖u j‖^2)) (ht : ∀ i, Continuous (fun t => ‖T i t f‖))
    (K : ι → κ → ℝ) (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hK : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i (J : Finset κ), ∑ j ∈ J, K i j ≤ R)
    (hc : ∀ j (I : Finset ι), ∑ i ∈ I, K i j ≤ C)
    (hT : ∀ i j t, ‖T i t (u j)‖ ≤ K i j*‖u j‖) :
    let m := fun i => ⨆ t, ‖T i t f‖
    Summable (fun i => (m i)^2) ∧ (∑' i, (m i)^2) ≤ (R*C)*(∑' j, ‖u j‖^2) := by
  classical
  let m := fun i => ⨆ t, ‖T i t f‖
  have hex (i : ι) : ∃ t, ∀ s, ‖T i s f‖ ≤ ‖T i t f‖ := by
    obtain ⟨t,_,h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (ht i).continuousOn
    exact ⟨t,fun s => h (mem_univ s)⟩
  choose t hmax using hex
  have hm (i : ι) : m i = ‖T i (t i) f‖ := by
    have hb : BddAbove (Set.range fun s => ‖T i s f‖) := by
      refine ⟨‖T i (t i) f‖,?_⟩
      rintro _ ⟨s,rfl⟩
      exact hmax i s
    exact le_antisymm (ciSup_le (hmax i)) (le_ciSup hb (t i))
  have hfin (I : Finset ι) : (∑ i ∈ I, (m i)^2) ≤ (R*C)*(∑' j, ‖u j‖^2) := by
    have H (J : Finset κ) := block_schur_fin I J K R C hR (fun j => ‖u j‖)
      (fun i => ‖T i (t i) (∑ j ∈ J, u j)‖) hK (fun i _ => ⟨norm_nonneg _,by
        rw [map_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hT i j _)⟩)
      (fun i => hr i J) (fun j => hc j I)
    have hlim (i : ι) : Tendsto (fun J : Finset κ => ‖T i (t i) (∑ j ∈ J, u j)‖^2) atTop (𝓝 ((m i)^2)) := by
      rw [hm]
      exact (((T i (t i)).continuous.continuousAt.tendsto.comp hu).norm.pow 2)
    apply le_of_tendsto' (tendsto_finsetSum I (fun i _ => hlim i))
    intro J
    exact (H J).trans (mul_le_mul_of_nonneg_left (h₂.sum_le_tsum J (fun j _ => sq_nonneg _)) (mul_nonneg hR hC))
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hfin,Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hfin⟩

end KS.Stability
