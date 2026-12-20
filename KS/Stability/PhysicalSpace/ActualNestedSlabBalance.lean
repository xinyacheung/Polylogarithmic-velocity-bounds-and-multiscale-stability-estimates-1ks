import KS.Stability.PhysicalSpace.ActualNestedPairIncrement
import KS.Stability.PhysicalSpace.NestedPairTraces
import KS.Stability.Estimates.PairedSplitIntegrability
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
  (D : NestedWallFamily T) (C : WallCutoffFamily T)
  {vc ec Mc vm em Mm : ℝ} {f g : CellL2}
  (W : ClampedEvolution φ hφ s D.childLeft D.childWidth vc ec Mc f)
  (V : ReverseClampedEvolution φ hφ s D.motherLeft D.motherWidth vm em Mm g)

set_option maxHeartbeats 650000 in
theorem actual_nested_slab_balance
    (hs : 0<s) (c : CellCoeffs) (hc : ∀ t,C.value t = c)
    (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b<T.val) (cost : ℝ)
    (bc cc bm cm : C(TimeInterval T,CellCoeffs))
    (hcf : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      bc t y= -(vc+ec*y.val-physicalKSHeightSlope φ hφ (s+t.val)
        (D.childLeft t+D.childWidth t*y.val))/D.childWidth t ∧
      cc t y=deriv (physicalKSHeightSlope φ hφ (s+t.val))
        (D.childLeft t+D.childWidth t*y.val)-ec/(2*D.childWidth t))
    (hcg : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      bm t y=(vm+em*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (D.motherLeft (timeReverse T t)+D.motherWidth (timeReverse T t)*y.val))/
          D.motherWidth (timeReverse T t) ∧
      cm t y=em/(2*D.motherWidth (timeReverse T t)))
    (hz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.test t x=0)
    (hdz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.testFirst t x=0)
    (hddz : ∀ t x,x ∉ Ioo (0:ℝ) 1 → C.testSecond t x=0) :
    let F := globalOperatorForce
      (explicitCurvatureTimeGenerator D.childWidth D.child_pos bc cc) W.curvature
    let B := explicitCurvatureTimeGenerator
      (D.motherWidth.comp (timeReverse T))
      (fun t => D.mother_pos (timeReverse T t)) bm cm
    let G := timeReflection T.val (globalOperatorForce B V.ageCurvature)
    let U := fun r => W.path (projIcc 0 T.val T.property r)
    let Y := fun r => V.physicalPath (projIcc 0 T.val T.property r)
    let A := nestedPairTransfer D C
    let P := nestedPairP D C W
    let Q := nestedPairQ D C V
    let E := fun r => inner ℝ (A r (U r)) (Y r)
    let J := fun h r => inner ℝ ((A (r+h)-A r) (U r)) (Y (r+h))
    Tendsto (fun h : ℝ => h⁻¹*(∫ r in a..b,J h r)) (𝓝[>] 0) (𝓝 cost) →
      E b-E a=(∫ r in a..b,inner ℝ (F r) (Q r))-(∫ r in a..b,inner ℝ (G r) (P r))+cost := by
  intro F B G U Y A P Q E J hcost
  have he (r : ℝ) : E r=inner ℝ (D.forward (projIcc 0 T.val T.property r)
      (cellMultiplication c (U r))) (Y r) := by
    let t := projIcc 0 T.val T.property r
    have hh := congrArg (fun z : CellCoeffs => inner ℝ (D.forward t (cellMultiplication z (U r))) (Y r)) (hc t)
    exact hh
  have heq := funext he
  obtain ⟨hm,hI,hr,_⟩ := physical_nested_pair_traces D (cellMultiplication c) φ hφ s hs
    vc ec Mc vm em Mm f g W V
  rw [← heq] at hm hI hr
  have H := actual_nested_pair_increment D C W V bc cc bm cm hcf hcg hz hdz hddz
  apply paired_slab_balance F G Q P E J cost a b T.val ha hab hb hm hI
    (hr a ha (hab.trans_lt hb)) (hr b (ha.trans hab) hb) _ hcost (fun h hh => H h hh.le)
  exact paired_split_integrability F G Q P E J a b T.val ha hab hb hI (fun h hh => H h hh.le)
end KS.Stability