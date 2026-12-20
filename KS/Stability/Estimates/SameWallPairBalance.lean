import KS.Stability.Estimates.PairedSlabBalance
import KS.Stability.Estimates.PairedPathSlab
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- For a common physical chart the transfer is the identity. Both weak forces
are tested on the opposite trajectory. There is no moving-geometry cost. -/
theorem same_wall_pair_balance (T : ℝ) (U V : ℝ → CellL2)
    (F G P Q : Lp CellL2 2 (volume : Measure ℝ))
    (hf : ∀ t u : ℝ,t ∈ Icc 0 T → u ∈ Icc 0 T → t ≤ u →
      cellResolventD2 (U u-U t)=∫ z in t..u,F z)
    (hg : ∀ t u : ℝ,t ∈ Icc 0 T → u ∈ Icc 0 T → t ≤ u →
      cellResolventD2 (V u-V t)=-(∫ z in t..u,G z))
    (hp : ∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T → U r=curvatureReconstruct (P r))
    (hq : ∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T → V r=curvatureReconstruct (Q r))
    (hc : ∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T → inner ℝ (F r) (Q r)=inner ℝ (G r) (P r))
    (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b<T)
    (hm : AEStronglyMeasurable (fun r => inner ℝ (U r) (V r)) volume)
    (hI : ∀ a b,IntervalIntegrable (fun r => inner ℝ (U r) (V r)) volume a b)
    (ca : ContinuousWithinAt (fun r => inner ℝ (U r) (V r)) (Ioi a) a)
    (cb : ContinuousWithinAt (fun r => inner ℝ (U r) (V r)) (Ioi b) b) :
    inner ℝ (U b) (V b)=inner ℝ (U a) (V a) := by
  let I := ContinuousLinearMap.id ℝ CellL2
  have K := paired_slab_balance F G Q P (fun r => inner ℝ (U r) (V r)) (fun _ _ => 0)
    0 a b T ha hab hb hm hI ca cb (fun _ _ => intervalIntegrable_const)
    (by simpa only [intervalIntegral.integral_zero,mul_zero] using
      (tendsto_const_nhds (f := 𝓝[>] (0:ℝ)) (x := (0:ℝ)) )) (fun h hh => by
      have H := paired_path_slab_increment T U V (fun _ => I) F G P Q hf hg hp
        (by simpa only [I,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply] using hq) h hh.le
      simpa [I] using H)
  have he : (∫ r in a..b,inner ℝ (F r) (Q r))=∫ r in a..b,inner ℝ (G r) (P r) := by
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (μ := volume) (s := Ioc a b) hc,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with r hr hs
    exact hr ⟨ha.trans_lt hs.1,hs.2.trans hb.le⟩
  rw [he,sub_self,add_zero] at K
  exact sub_eq_zero.mp K
end KS.Stability