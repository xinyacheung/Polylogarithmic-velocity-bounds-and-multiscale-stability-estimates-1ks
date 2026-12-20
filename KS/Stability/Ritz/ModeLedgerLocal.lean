import KS.Stability.Ritz.ModeLedgerCutoff

open Set MeasureTheory Finset
set_option maxRecDepth 8000
namespace KS.Stability.RitzModeLedger

noncomputable def localMeasure := shockRitzCellMeasure 0 32
instance : IsFiniteMeasure localMeasure := by unfold localMeasure;infer_instance
noncomputable def localEnergy (g : ℝ → ℝ) : ℝ := ∫ x,(g x)^2 ∂localMeasure

theorem local_measure_le : localMeasure ≤ ritzHalfMeasure := by
  change volume.restrict (Ioc 0 (0+32:ℝ)) ≤ volume.restrict (Ioi 0)
  rw [zero_add];exact Measure.restrict_mono (fun _ hx => hx.1) le_rfl

theorem local_energy_interval (g : ℝ → ℝ) : localEnergy g = ∫ x in (0:ℝ)..32,(g x)^2 := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  simp [localEnergy,localMeasure,shockRitzCellMeasure]

theorem local_cutoff (g : ℝ → ℝ) : cutoff g =ᵐ[localMeasure] g := by
  have H : ∀ᵐ x ∂localMeasure, x∈supportInterval := by
    simpa [localMeasure,shockRitzCellMeasure,supportInterval] using
      (ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=32)))
  exact H.mono (fun x hx => indicator_of_mem hx _)

theorem local_projected_norm (f : ℕ → ℝ) : localEnergy (projected f) = energy f := by
  have H := (projected_norm f).2
  rw [←cutoff_projected f] at H
  have J : (fun x => (cutoff (projected f) x)^2) =
      supportInterval.indicator (fun x => (projected f x)^2) := by
    funext x;by_cases hx : x∈supportInterval <;> simp [cutoff,hx]
  rw [J,integral_indicator (show MeasurableSet supportInterval from measurableSet_Ioc),restricted] at H
  exact H

theorem remainder_data (g : ℝ → ℝ) (gm : Measurable g) (gi : MemLp g 2 ritzHalfMeasure) :
    let R := remainder g
    Measurable R ∧ MemLp R 2 ritzHalfMeasure ∧ (∀ x>32,R x=0) ∧
    ∀ i<4096,(∫ x in gridPoint i..gridPoint (i+1),R x)=0 := by
  intro R
  refine ⟨(gm.sub (projected_measurable _)).indicator measurableSet_Ioc,
    (gi.sub (projected_norm _).1).indicator (show MeasurableSet supportInterval from measurableSet_Ioc).nullMeasurableSet,?_,?_⟩
  · intro x hx;exact indicator_of_notMem (fun H : x∈supportInterval => (not_le_of_gt hx) H.2) (fun y => g y-projected (coeff g) y)
  · intro i hi
    have low : 0≤gridPoint i := by dsimp [gridPoint];positivity
    have top : gridPoint (i+1)≤32 := by
      have u : ((i+1:ℕ):ℝ)≤4096 := by exact_mod_cast hi
      dsimp [gridPoint];linarith
    have inc : gridPoint i≤gridPoint (i+1) := by dsimp [gridPoint];push_cast;linarith
    have sub : Ioc (gridPoint i) (gridPoint (i+1)) ⊆ supportInterval :=
      fun x h => ⟨low.trans_lt h.1,h.2.trans top⟩
    have C : (∫ x in gridPoint i..gridPoint (i+1),R x) =
        ∫ x in gridPoint i..gridPoint (i+1),g x-projected (coeff g) x := by
      apply intervalIntegral.integral_congr_ae;filter_upwards with x hx
      rw [uIoc_of_le inc] at hx
      exact indicator_of_mem (sub hx) (fun y => g y-projected (coeff g) y)
    rw [C];apply (projection_cells g).2.2 i hi
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le inc).mpr
    have J := gi.mono_measure (Measure.restrict_mono
      (show Ioc (gridPoint i) (gridPoint (i+1)) ⊆ Ioi 0 from fun x h => low.trans_lt h.1) le_rfl)
    exact J.integrable (by norm_num)

theorem local_partition (g w : ℝ → ℝ) (l : ℕ → ℝ) (wc : Continuous w)
    (gi : MemLp g 2 ritzHalfMeasure)
    (fl : ∀ i<4096,∀ x∈Icc (gridPoint i) (gridPoint (i+1)),l i≤w x)
    (sl : ∀ i<4096,0.62≤l i) :
    energy (coeff g)+localEnergy (remainder g) = localEnergy g ∧
    diag l (coeff g)+0.62*localEnergy (remainder g)≤∫ x,w x*(g x)^2 ∂localMeasure := by
  have gl := gi.mono_measure local_measure_le
  have pl := (projected_norm (coeff g)).1.mono_measure local_measure_le
  have eq (h : ℝ → ℝ) : Integrable h localMeasure → IntervalIntegrable h volume 0 32 := by
    intro I;apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
    simpa only [IntegrableOn,localMeasure,shockRitzCellMeasure,zero_add] using I
  have H := mesh_energy g w l wc (eq _ (gl.integrable (by norm_num))) (eq _ gl.integrable_sq)
    (eq _ (gl.sub pl).integrable_sq) fl sl
  have E : localEnergy (remainder g) = ∫ x in (0:ℝ)..32,(g x-projected (coeff g) x)^2 := by
    rw [←local_energy_interval (fun x => g x-projected (coeff g) x)]
    exact integral_congr_ae ((local_cutoff _).mono (fun x hx => congrArg (·^2) hx))
  rw [E,local_energy_interval g]
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤32),localMeasure,shockRitzCellMeasure,zero_add] using H

end KS.Stability.RitzModeLedger