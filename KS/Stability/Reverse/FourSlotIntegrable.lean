import KS.Stability.Reverse.TimeSlotIntegrable
import KS.Stability.Clamped.ReverseActualRoughTimeLimit
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
theorem reverse_smooth_limit_integrable {a b : ℝ} (hab : a≤b) (j : ℕ → ℝ → Fin 3 → C(ℝ,ℝ))
    (cj : ∀ n,Continuous (fun r => restrictTriple (j n r))) (i : Fin 3)
    (g : ℝ → ℝ → ℝ) (K : ℝ) (x y : ℝ → CellL2)
    (hx : MemLp x 2 (volume.restrict (Ioc a b))) (hy : MemLp y 2 (volume.restrict (Ioc a b)))
    (hb : ∀ n,∀ᵐ r ∂volume.restrict (Ioc a b),∀ᵐ u ∂cellMeasure,|j n r i u|≤K)
    (hc : ∀ᵐ r ∂volume.restrict (Ioc a b),∀ᵐ u ∂cellMeasure,Tendsto (fun n => j n r i u) atTop (𝓝 (g r u))) :
    IntervalIntegrable (fun r => roughCellPair (g r) (x r) (y r)) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  have H := (smooth_slot_limit hab j cj i g K x y hx hy hb hc).1
  exact reverse_time_slot_integrable (fun n r => j n r i) g K x y hx hy
    (fun n => ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (H n)).aestronglyMeasurable) hb hc

theorem reverse_four_slot_integrable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (_hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (_hbc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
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
    let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t)) b c) W.ageCurvature
    let P := fun r => W.agePath (projIcc 0 T.val T.property r)
    IntervalIntegrable (fun r => roughCellPair (g 0 r) (F r) (W.ageCurvature r)) volume a h ∧
    IntervalIntegrable (fun r => roughCellPair (g 1 r) (F r) (cellVolterra (W.ageCurvature r))) volume a h ∧
    IntervalIntegrable (fun r => roughCellPair (g 2 r) (F r) (P r)) volume a h ∧
    IntervalIntegrable (fun r => roughCellPair (gt r) (P r) (P r)) volume a h := by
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
  have h0 := reverse_smooth_limit_integrable hah j cj 0 (g 0) K F W.ageCurvature iF iz (fun n => hb n 0) (hjlim 0)
  have h1 := reverse_smooth_limit_integrable hah j cj 1 (g 1) K F _ iF idp (fun n => hb n 1) (hjlim 1)
  have h2 := reverse_smooth_limit_integrable hah j cj 2 (g 2) K F P iF ip (fun n => hb n 2) (hjlim 2)
  have h3 := reverse_smooth_limit_integrable hah w (fun n => (cmp n).1) 0 gt K P P ip ip hbt hwlim
  exact ⟨h0,h1,h2,h3⟩

end KS.Stability
