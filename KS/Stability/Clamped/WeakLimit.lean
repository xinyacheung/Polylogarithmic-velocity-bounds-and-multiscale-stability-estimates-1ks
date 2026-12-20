import KS.Stability.Clamped.IntegratedEnergy
import Mathlib.Analysis.InnerProductSpace.Dual
open Set Filter
open scoped Topology RealInnerProductSpace
namespace KS.Stability

/-- All Galerkin quantities can use the same ultrafilter. No diagonal
subsequence or separability hypothesis enters simultaneous weak passage. -/
theorem hilbert_weak_limit {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (L : Ultrafilter ι) (u : ι → H) (C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ i,‖u i‖ ≤ C) :
    ∃ z : H, ‖z‖ ≤ C ∧ ∀ x : H,Tendsto (fun i => inner ℝ (u i) x) L (𝓝 (inner ℝ z x)) := by
  classical
  have lim (x : H) : ∃ v : ℝ, ‖v‖ ≤ C*‖x‖ ∧
      Tendsto (fun i => inner ℝ (u i) x) L (𝓝 v) := by
    let m := fun i => inner ℝ (u i) x
    have mem : Metric.closedBall (0:ℝ) (C*‖x‖) ∈ L.map m := by
      rw [Ultrafilter.mem_map]
      apply Filter.Eventually.of_forall
      intro i
      simpa [m,Metric.mem_closedBall,dist_zero_right] using
        (norm_inner_le_norm (𝕜 := ℝ) (u i) x).trans (mul_le_mul_of_nonneg_right (hu i) (norm_nonneg x))
    obtain ⟨v,hv,h⟩ := (isCompact_closedBall (0:ℝ) (C*‖x‖)).ultrafilter_le_nhds' (L.map m) mem
    exact ⟨v,by simpa [Metric.mem_closedBall,dist_zero_right] using hv,h⟩
  choose v hv ht using lim
  let F : H →ₗ[ℝ] ℝ := {
    toFun := v
    map_add' := fun x y => tendsto_nhds_unique (ht (x+y)) (by simpa only [inner_add_right] using (ht x).add (ht y))
    map_smul' := fun a x => tendsto_nhds_unique (ht (a • x)) (by simpa only [real_inner_smul_right,smul_eq_mul,RingHom.id_apply] using (ht x).const_mul a) }
  let B := F.mkContinuous C hv
  let z := (InnerProductSpace.toDual ℝ H).symm B
  have hn : ‖z‖ ≤ C := by
    simpa [z,B] using F.mkContinuous_norm_le hC hv
  refine ⟨z,hn,fun x => ?_⟩
  rw [show inner ℝ z x=B x from InnerProductSpace.toDual_symm_apply]
  exact ht x

end KS.Stability