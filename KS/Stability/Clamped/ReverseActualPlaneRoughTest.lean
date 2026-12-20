import KS.Stability.Estimates.FourSlotApproximationData
import KS.Stability.Clamped.ReverseActualRoughTimeLimit
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
theorem reverse_actual_plane_rough_test {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hbc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (a h : ℝ) (ha : 0≤a) (hah : a≤h) (ht : h<T.val)
    (g : Fin 3 → TestPlane → ℝ) (gt : TestPlane → ℝ) (M₀ : ℝ)
    (hg : ∀ i,Measurable (g i)) (htg : Measurable gt) (hc : Continuous (g 0))
    (hb : ∀ i z,|g i z|≤M₀) (hbt : ∀ z,|gt z|≤M₀)
    (d₀ : PlaneTestAxis (g 0) (g 1) (0,1))
    (d₁ : PlaneTestAxis (g 1) (g 2) (0,1))
    (dt : PlaneTestAxis (g 0) gt (1,0)) :
    let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t)) b c) W.ageCurvature
    let P := fun r => W.agePath (projIcc 0 T.val T.property r)
    roughCellPair (fun y => g 0 (h,y)) (P h) (P h)-roughCellPair (fun y => g 0 (a,y)) (P a) (P a)=
      2*(∫ r in a..h,roughCellPair (fun y => g 0 (r,y)) (F r) (W.ageCurvature r))+
      4*(∫ r in a..h,roughCellPair (fun y => g 1 (r,y)) (F r) (cellVolterra (W.ageCurvature r)))+
      2*(∫ r in a..h,roughCellPair (fun y => g 2 (r,y)) (F r) (P r))+
        (∫ r in a..h,roughCellPair (fun y => gt (r,y)) (P r) (P r)) := by
  obtain ⟨J⟩ := four_slot_approximation_exists a h M₀ g gt hg htg hc hb hbt d₀ d₁ dt
  exact reverse_actual_rough_test_limit W hs hd b c hbc a h ha hah ht J.j J.w J.continuous J.time J.space
    (fun i r y => g i (r,y)) (fun r y => gt (r,y)) M₀ J.bound J.timeBound J.limit J.timeLimit J.ends

end KS.Stability