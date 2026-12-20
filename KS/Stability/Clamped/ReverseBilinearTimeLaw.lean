import KS.Stability.Clamped.ReverseGreen
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}

local instance : CompleteSpace curvatureSpace :=
  (LinearMap.range cellResolventD2.toLinearMap).isClosed_topologicalClosure.completeSpace_coe

/-- Unlike an existential time profile, this is the specified projection of
the actual curvature generator. It is shared by both time directions. -/
noncomputable def explicitCurvatureTimeGenerator
    (d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (b c : C(TimeInterval T, CellCoeffs)) : GreenFamily T :=
  ⟨fun t => curvatureProjection.comp (curvatureGenerator d hd b c t),
    continuous_const.clm_comp (curvatureGenerator d hd b c).continuous⟩

theorem curvature_projection_pair_mem (z h : CellL2)
    (hh : h ∈ curvatureSpace) :
    inner ℝ (curvatureProjection z) h = inner ℝ z h := by
  have H := Submodule.starProjection_inner_eq_zero (K := curvatureSpace) z h hh
  change inner ℝ (z-curvatureProjection z) h = 0 at H
  rw [inner_sub_left] at H
  exact (sub_eq_zero.mp H).symm

theorem explicit_curvature_generator_pair
    (d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (b c : C(TimeInterval T, CellCoeffs)) (t : TimeInterval T)
    (z h : CellL2) (hh : h ∈ curvatureSpace) :
    inner ℝ (explicitCurvatureTimeGenerator d hd b c t z) h =
      (-(d t)⁻¹^4) * inner ℝ z h +
        inner ℝ (curvatureReconstruct z) (curvatureLower d hd b c t h) := by
  change inner ℝ (curvatureProjection (curvatureGenerator d hd b c t z)) h = _
  rw [curvature_projection_pair_mem _ _ hh]
  change inner ℝ ((-(d t)⁻¹^4) • z +
    (ContinuousLinearMap.adjoint (curvatureLower d hd b c t)) (curvatureReconstruct z)) h = _
  rw [inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]

/-- Strengthening the common time law: the family B is fixed explicitly.
Only the existing direction-free Green dual-integral machinery is used. -/
theorem green_explicit_energy_time_law
    (d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (b c : C(TimeInterval T, CellCoeffs)) (w : TimeInterval T → CellL2)
    (f : CellL2) (H : GreenTrace (greenGenerator d hd b c) w f)
    (Z : TimeL2 T)
    (hz : ∀ᵐ r ∂timeMeasure T,
      w (projIcc 0 T.val T.property r) = curvatureReconstruct (Z r)) :
    let B := explicitCurvatureTimeGenerator d hd b c
    let θ := projIcc 0 T.val T.property
    let F := fun r => B (θ r) (Z r)
    MemLp F 2 (timeMeasure T) ∧
      ∀ t : TimeInterval T, cellResolventD2 (w t-f) = ∫ r in (0:ℝ)..t.val, F r := by
  let A := curvatureGenerator d hd b c
  let B := explicitCurvatureTimeGenerator d hd b c
  let θ := projIcc 0 T.val T.property
  let F := fun r => A (θ r) (Z r)
  refine ⟨time_operator_memLp B Z, fun t => ?_⟩
  have hI : IntervalIntegrable F volume 0 t.val := time_operator_integrable A Z t
  have eqn := curvature_dual_integral (w t-f) F t.property.1 hI (fun q => by
    refine (green_trace_curvature_equation d hd b c H Z hz q t).trans ?_
    rw [intervalIntegral.integral_of_le t.property.1, intervalIntegral.integral_of_le t.property.1]
    apply integral_congr_ae
    have hz' := ae_mono (Measure.restrict_mono_set (μ := (volume : Measure ℝ))
      (Ioc_subset_Ioc_right t.property.2)) hz
    filter_upwards [hz'] with r hr
    rw [hr]
    exact (curvature_generator_pair d hd b c (θ r) (Z r) q).symm)
  refine eqn.trans ?_
  rw [intervalIntegral.integral_of_le t.property.1, intervalIntegral.integral_of_le t.property.1]
  exact (ContinuousLinearMap.integral_comp_comm curvatureProjection hI.1).symm

/-- One null set, then all admissible test curvatures; the path on the right
is the same actual path as in the time law. -/
theorem green_explicit_energy_pair
    (d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (b c : C(TimeInterval T, CellCoeffs)) (w : TimeInterval T → CellL2)
    (Z : TimeL2 T)
    (hz : ∀ᵐ r ∂timeMeasure T,
      w (projIcc 0 T.val T.property r) = curvatureReconstruct (Z r)) :
    ∀ᵐ r ∂timeMeasure T, ∀ h : CellL2, h ∈ curvatureSpace →
      inner ℝ (explicitCurvatureTimeGenerator d hd b c
        (projIcc 0 T.val T.property r) (Z r)) h =
        (-(d (projIcc 0 T.val T.property r))⁻¹^4) * inner ℝ (Z r) h +
          inner ℝ (w (projIcc 0 T.val T.property r))
            (curvatureLower d hd b c (projIcc 0 T.val T.property r) h) := by
  filter_upwards [hz] with r hr
  intro h hh
  have H := explicit_curvature_generator_pair d hd b c
    (projIcc 0 T.val T.property r) (Z r) h hh
  rw [← hr] at H
  exact H

/-- Forward physical path: coefficients are the previously identified true
adjoint coefficients, including the actual q-pressure term. -/
theorem forward_explicit_bilinear_time_law
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (v e M : ℝ) (f : CellL2) (W : ClampedEvolution φ hφ s l d v e M f)
    (b c : C(TimeInterval T, CellCoeffs))
    (hc : ∀ t : TimeInterval T, ∀ y : Icc (0:ℝ) 1,
      b t y = -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y = deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t)) :
    let θ := projIcc 0 T.val T.property
    let F := fun r => explicitCurvatureTimeGenerator d hd b c (θ r) (W.curvature r)
    MemLp F 2 (timeMeasure T) ∧
      (∀ t : TimeInterval T, cellResolventD2 (W.path t-f) = ∫ r in (0:ℝ)..t.val, F r) ∧
      ∀ᵐ r ∂timeMeasure T, ∀ h : CellL2, h ∈ curvatureSpace →
        inner ℝ (F r) h = (-(d (θ r))⁻¹^4) * inner ℝ (W.curvature r) h +
          inner ℝ (W.path (θ r)) (curvatureLower d hd b c (θ r) h) := by
  have hz : ∀ᵐ r ∂timeMeasure T,
      W.path (projIcc 0 T.val T.property r) = curvatureReconstruct (W.curvature r) :=
    (clamped_curvature_slices W).mono (fun _ h => h.1)
  have H := green_explicit_energy_time_law d hd b c W.path f
    (physical_green_trace φ hφ s l d hd v e M f W b c hc) W.curvature hz
  exact ⟨H.1, H.2, green_explicit_energy_pair d hd b c W.path W.curvature hz⟩

/-- Reverse physical path in terminal age; this uses the original generator
as the test operator and the genuine reflected width. -/
theorem reverse_explicit_bilinear_time_law
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (v e M : ℝ) (g : CellL2) (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (b c : C(TimeInterval T, CellCoeffs))
    (hc : ∀ t : TimeInterval T, ∀ y : Icc (0:ℝ) 1,
      b t y = (v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y = e/(2*d (timeReverse T t))) :
    let dr := d.comp (timeReverse T)
    let hdr := fun t => hd (timeReverse T t)
    let θ := projIcc 0 T.val T.property
    let F := fun r => explicitCurvatureTimeGenerator dr hdr b c (θ r) (W.ageCurvature r)
    MemLp F 2 (timeMeasure T) ∧
      (∀ t : TimeInterval T, cellResolventD2 (W.agePath t-g) = ∫ r in (0:ℝ)..t.val, F r) ∧
      ∀ᵐ r ∂timeMeasure T, ∀ h : CellL2, h ∈ curvatureSpace →
        inner ℝ (F r) h = (-(dr (θ r))⁻¹^4) * inner ℝ (W.ageCurvature r) h +
          inner ℝ (W.agePath (θ r)) (curvatureLower dr hdr b c (θ r) h) := by
  have hz : ∀ᵐ r ∂timeMeasure T,
      W.agePath (projIcc 0 T.val T.property r) = curvatureReconstruct (W.ageCurvature r) :=
    W.toCurvaturePath.reconstruction.mono (fun _ h => h.symm)
  have H := green_explicit_energy_time_law (d.comp (timeReverse T))
    (fun t => hd (timeReverse T t)) b c W.agePath g
    (reverse_green_trace φ hφ s l d hd v e M g W b c hc) W.ageCurvature hz
  exact ⟨H.1, H.2, green_explicit_energy_pair (d.comp (timeReverse T))
    (fun t => hd (timeReverse T t)) b c W.agePath W.ageCurvature hz⟩

/-- The sign change in original physical time is recorded as an exact
two-endpoint increment. No pointwise derivative of an L² profile is assumed. -/
theorem reverse_explicit_physical_increment
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (v e M : ℝ) (g : CellL2) (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (b c : C(TimeInterval T, CellCoeffs))
    (hc : ∀ t : TimeInterval T, ∀ y : Icc (0:ℝ) 1,
      b t y = (v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y = e/(2*d (timeReverse T t)))
    (t₁ t₂ : TimeInterval T) :
    let B := explicitCurvatureTimeGenerator (d.comp (timeReverse T))
      (fun t => hd (timeReverse T t)) b c
    let F := fun r => B (projIcc 0 T.val T.property r) (W.ageCurvature r)
    cellResolventD2 (W.physicalPath t₂-W.physicalPath t₁) =
      -(∫ r in (T.val-t₂.val)..(T.val-t₁.val), F r) := by
  intro B F
  let u₁ := timeReverse T t₁
  let u₂ := timeReverse T t₂
  have H := (reverse_explicit_bilinear_time_law φ hφ s l d hd v e M g W b c hc).2.1
  have h₁ := H u₁
  have h₂ := H u₂
  have hi₁ : IntervalIntegrable F volume 0 u₁.val := time_operator_integrable B W.ageCurvature u₁
  have hi₂ : IntervalIntegrable F volume 0 u₂.val := time_operator_integrable B W.ageCurvature u₂
  have hsum := intervalIntegral.integral_add_adjacent_intervals hi₂ (hi₂.symm.trans hi₁)
  have hlin : cellResolventD2 (W.physicalPath t₂-W.physicalPath t₁) =
      cellResolventD2 (W.agePath u₂-g)-cellResolventD2 (W.agePath u₁-g) := by
    simp only [map_sub, ReverseClampedEvolution.physicalPath, u₁, u₂]
    abel
  rw [hlin, h₂, h₁]
  change (∫ r in (0:ℝ)..u₂.val, F r) - (∫ r in (0:ℝ)..u₁.val, F r) =
    -(∫ r in u₂.val..u₁.val, F r)
  rw [← hsum]
  abel

end KS.Stability
