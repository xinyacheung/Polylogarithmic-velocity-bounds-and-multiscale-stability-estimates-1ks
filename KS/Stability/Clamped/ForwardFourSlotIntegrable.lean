import KS.Stability.Reverse.FourSlotIntegrable
import KS.Stability.Clamped.ForwardActualSpatialGenerator
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem actual_forward_four_slot_integrable
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ClampedEvolution φ hφ s l d v e M f) (_hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (_hbc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y= -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t))
    (a h : ℝ) (ha : 0≤a) (hah : a≤h) (ht : h<T.val) (j w : ℕ → ℝ → Fin 3 → C(ℝ,ℝ))
    (hw : ∀ n i,Continuous (fun z : ℝ × Icc (0:ℝ) 1 => w n z.1 i z.2.val))
    (hder : ∀ n t y i,HasDerivAt (fun r => j n r i y) (w n t i y) t)
    (_hspace : ∀ n t,t∈Icc a h → ∀ g ∈ ({j n t,w n t} : Set (Fin 3 → C(ℝ,ℝ))),
      (∀ y,HasDerivAt (g 0) (g 1 y) y) ∧ (∀ y,HasDerivAt (g 1) (g 2 y) y))
    (g : Fin 3 → ℝ → ℝ → ℝ) (gt : ℝ → ℝ → ℝ) (K : ℝ)
    (hb : ∀ n i,∀ᵐ r ∂volume.restrict (Ioc a h),∀ᵐ u ∂cellMeasure,|j n r i u|≤K)
    (hbt : ∀ n,∀ᵐ r ∂volume.restrict (Ioc a h),∀ᵐ u ∂cellMeasure,|w n r 0 u|≤K)
    (hjlim : ∀ i,∀ᵐ r ∂volume.restrict (Ioc a h),∀ᵐ u ∂cellMeasure,Tendsto (fun n => j n r i u) atTop (𝓝 (g i r u)))
    (hwlim : ∀ᵐ r ∂volume.restrict (Ioc a h),∀ᵐ u ∂cellMeasure,Tendsto (fun n => w n r 0 u) atTop (𝓝 (gt r u)))
    (_hend : ∀ r ∈ ({a,h} : Set ℝ),(∀ n,∀ᵐ u ∂cellMeasure,|j n r 0 u|≤K) ∧
      (∀ᵐ u ∂cellMeasure,Tendsto (fun n => j n r 0 u) atTop (𝓝 (g 0 r u)))) :
    let F := globalOperatorForce (explicitCurvatureTimeGenerator d hd b c) W.curvature
    let P := fun r => W.path (projIcc 0 T.val T.property r)
    IntervalIntegrable (fun r => roughCellPair (g 0 r) (F r) (W.curvature r)) volume a h ∧
    IntervalIntegrable (fun r => roughCellPair (g 1 r) (F r) (cellVolterra (W.curvature r))) volume a h ∧
    IntervalIntegrable (fun r => roughCellPair (g 2 r) (F r) (P r)) volume a h ∧
    IntervalIntegrable (fun r => roughCellPair (gt r) (P r) (P r)) volume a h := by
  intro F P
  have cmp (n : ℕ) := smooth_spacetime_test_compact (j n) (w n) (hw n) (hder n)
  have cj (n : ℕ) : Continuous (fun r => restrictTriple (j n r)) :=
    continuous_iff_continuousAt.mpr fun r => ((cmp n).2 r).continuousAt
  have sub : Ioc a h ⊆ Ioc (0:ℝ) T.val := fun _ hr => ⟨ha.trans_lt hr.1,hr.2.trans ht.le⟩
  have μle := Measure.restrict_mono_set (μ := volume) sub
  have iF := (Lp.memLp F).mono_measure (Measure.restrict_le_self (s := Ioc a h))
  have ip := (actual_clamped_path_memLp W).mono_measure μle
  have iz := (Lp.memLp W.curvature).mono_measure μle
  have idp := (time_volterra_memLp _ (Lp.memLp W.curvature)).mono_measure μle
  have h0 := reverse_smooth_limit_integrable hah j cj 0 (g 0) K F W.curvature iF iz (fun n => hb n 0) (hjlim 0)
  have h1 := reverse_smooth_limit_integrable hah j cj 1 (g 1) K F _ iF idp (fun n => hb n 1) (hjlim 1)
  have h2 := reverse_smooth_limit_integrable hah j cj 2 (g 2) K F P iF ip (fun n => hb n 2) (hjlim 2)
  have h3 := reverse_smooth_limit_integrable hah w (fun n => (cmp n).1) 0 gt K P P ip ip hbt hwlim
  exact ⟨h0,h1,h2,h3⟩
end KS.Stability
