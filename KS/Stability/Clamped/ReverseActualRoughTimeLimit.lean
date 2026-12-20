import KS.Stability.Estimates.SmoothSlotLimit
import KS.Stability.Clamped.ReverseSmoothSpaceTimeTest
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Actual clamped weak time chain under bounded smooth approximations
on a compact positive-time interval. Only four limiting coefficient
slots occur: q, q_y, q_yy and q_t. -/
theorem reverse_actual_rough_test_limit {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hbc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (a h : ℝ) (ha : 0≤a) (hah : a≤h) (ht : h<T.val) (j w : ℕ → ℝ → Fin 3 → C(ℝ,ℝ))
    (hw : ∀ n i,Continuous (fun z : ℝ × Icc (0:ℝ) 1 => w n z.1 i z.2.val))
    (hder : ∀ n t y i,HasDerivAt (fun r => j n r i y) (w n t i y) t)
    (hspace : ∀ n t,t∈Icc a h → ∀ g ∈ ({j n t,w n t} : Set (Fin 3 → C(ℝ,ℝ))),
      (∀ y,HasDerivAt (g 0) (g 1 y) y) ∧ (∀ y,HasDerivAt (g 1) (g 2 y) y))
    (g : Fin 3 → ℝ → ℝ → ℝ) (gt : ℝ → ℝ → ℝ) (K : ℝ)
    (hb : ∀ n i,∀ᵐ r ∂volume.restrict (Ioc a h),∀ᵐ u ∂cellMeasure,|j n r i u|≤K)
    (hbt : ∀ n,∀ᵐ r ∂volume.restrict (Ioc a h),∀ᵐ u ∂cellMeasure,|w n r 0 u|≤K)
    (hjlim : ∀ i,∀ᵐ r ∂volume.restrict (Ioc a h),∀ᵐ u ∂cellMeasure,Tendsto (fun n => j n r i u) atTop (𝓝 (g i r u)))
    (hwlim : ∀ᵐ r ∂volume.restrict (Ioc a h),∀ᵐ u ∂cellMeasure,Tendsto (fun n => w n r 0 u) atTop (𝓝 (gt r u)))
    (hend : ∀ r ∈ ({a,h} : Set ℝ),(∀ n,∀ᵐ u ∂cellMeasure,|j n r 0 u|≤K) ∧
      (∀ᵐ u ∂cellMeasure,Tendsto (fun n => j n r 0 u) atTop (𝓝 (g 0 r u)))) :
    let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t)) b c) W.ageCurvature
    let P := fun r => W.agePath (projIcc 0 T.val T.property r)
    roughCellPair (g 0 h) (P h) (P h)-roughCellPair (g 0 a) (P a) (P a)=
      2*(∫ r in a..h,roughCellPair (g 0 r) (F r) (W.ageCurvature r))+
      4*(∫ r in a..h,roughCellPair (g 1 r) (F r) (cellVolterra (W.ageCurvature r)))+
      2*(∫ r in a..h,roughCellPair (g 2 r) (F r) (P r))+
        (∫ r in a..h,roughCellPair (gt r) (P r) (P r)) := by
  intro F P
  have cmp (n : ℕ) := smooth_spacetime_test_compact (j n) (w n) (hw n) (hder n)
  have cj (n : ℕ) : Continuous (fun r => restrictTriple (j n r)) :=
    continuous_iff_continuousAt.mpr fun r => ((cmp n).2 r).continuousAt
  have sub : Ioc a h ⊆ Ioc (0:ℝ) T.val := fun _ hr => ⟨ha.trans_lt hr.1,hr.2.trans ht.le⟩
  have μle := Measure.restrict_mono_set (μ := volume) sub
  have iF := (Lp.memLp F).mono_measure (Measure.restrict_le_self (s := Ioc a h))
  have ip := (reverse_age_path_memLp W).mono_measure μle
  have iz := (Lp.memLp W.ageCurvature).mono_measure μle
  have idp := (time_volterra_memLp _ (Lp.memLp W.ageCurvature)).mono_measure μle
  have h0 := smooth_slot_limit hah j cj 0 (g 0) K F W.ageCurvature iF iz (fun n => hb n 0) (hjlim 0)
  have h1 := smooth_slot_limit hah j cj 1 (g 1) K F _ iF idp (fun n => hb n 1) (hjlim 1)
  have h2 := smooth_slot_limit hah j cj 2 (g 2) K F P iF ip (fun n => hb n 2) (hjlim 2)
  have h3 := smooth_slot_limit hah w (fun n => (cmp n).1) 0 gt K P P ip ip hbt hwlim
  have endpoint (r : ℝ) (hr : r∈({a,h} : Set ℝ)) := cell_pair_bounded_limit (fun n => j n r 0)
    (g 0 r) K (hend r hr).1 (hend r hr).2 (P r) (P r)
  apply tendsto_nhds_unique ((endpoint h (by simp)).sub (endpoint a (by simp)))
  apply ((((h0.2.const_mul 2).add (h1.2.const_mul 4)).add (h2.2.const_mul 2)).add h3.2).congr
  intro n
  have H := reverse_smooth_spacetime_test W hs hd b c hbc a h ha hah ht (j n) (w n) (hw n) (hder n) (hspace n)
  change inner ℝ (P h) (cellMulC (j n h 0) (P h))-inner ℝ (P a) (cellMulC (j n a 0) (P a))=
    ∫ r in a..h,2*inner ℝ (F r) (cellMulC (j n r 0) (W.ageCurvature r))+
      4*inner ℝ (F r) (cellMulC (j n r 1) (cellVolterra (W.ageCurvature r)))+
      2*inner ℝ (F r) (cellMulC (j n r 2) (P r))+inner ℝ (P r) (cellMulC (w n r 0) (P r)) at H
  rw [intervalIntegral.integral_add (((h0.1 n).const_mul 2).add ((h1.1 n).const_mul 4) |>.add ((h2.1 n).const_mul 2)) (h3.1 n),
    intervalIntegral.integral_add (((h0.1 n).const_mul 2).add ((h1.1 n).const_mul 4)) ((h2.1 n).const_mul 2),
    intervalIntegral.integral_add ((h0.1 n).const_mul 2) ((h1.1 n).const_mul 4)] at H
  simpa only [intervalIntegral.integral_const_mul] using H.symm
end KS.Stability