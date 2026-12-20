import KS.Stability.PhysicalSpace.LayerMaterialTraces
import KS.Stability.PhysicalSpace.LayerCutoffSpatialPairing
import KS.Stability.PhysicalSpace.LinearizedHeightEnergyRectangle

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

theorem boundedMeasurableOnRect_fin_sum {k : ℕ} (rect : Set (ℝ × ℝ))
    (f : Fin k → ℝ × ℝ → ℝ) (hf : ∀ j, BoundedMeasurableOnRect rect (f j)) :
    BoundedMeasurableOnRect rect (fun p => ∑ j, f j p) := by
  classical
  have H (u : Finset (Fin k)) : BoundedMeasurableOnRect rect (fun p => ∑ j ∈ u, f j p) := by
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (BoundedMeasurableOnRect.const (S := rect) 0)
    | insert j u hj ih => simpa only [Finset.sum_insert hj] using (hf j).add ih
  exact H Finset.univ

set_option maxHeartbeats 2600000 in
/-- Exact cutoff identity for the actual primitive with one finite-layer
weight. The potential contains q/2 only once. All powers of A use the
total slope, and the original cutoff and drift errors are retained. -/
theorem IsPhysicalLinearizedHeight.regularized_layer_cutoff_energy_rectangle {k : ℕ}
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ x, (ρ x).im = 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ) (a₀ c₀ : TimeInterval T)
    (ha₀ : 0 < (a₀ : ℝ)) (hac₀ : (a₀ : ℝ) ≤ c₀)
    (h θ : Fin k → ℝ) (hh : ∀ j, 0 < h j) {l r : ℝ} (hlr : l ≤ r)
    (hl : χ l = 0) (hr : χ r = 0) (hdl : deriv χ l = 0) (hdr : deriv χ r = 0) :
    let a := (s : ℝ)+(a₀ : ℝ)
    let c := (s : ℝ)+(c₀ : ℝ)
    let hac : a ≤ c := add_le_add (le_refl _) hac₀
    let B := fun t x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
    let U := physicalKSHeightSlope φ hφ
    let κ := centeredLinearizedHeightKernel ρ
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P κ
    let W := fun t x => χ x*V t x
    let Y := fun t x => Real.exp (-B t x)*W t x
    let Q := fun t x => Real.exp (-B t x)*Y t x
    let A := fun t => deriv (B t)
    let z := fun t y => ((h1D1 (P (Set.projIcc 0 (T : ℝ) T.property (t-s)))) y).re
    let R := fun t x => χ x*centeredLinearizedHeightDriftError ρ (U t) (z t) x +
      linearizedHeightCutoffSource χ (V t) (U t) x
    let M := fun t x => ∑ j, (θ j/2)*(physicalKSHeightLinearTerm φ hφ t x -
      physicalKSFootError φ hφ (h j) hac (t,x) + physicalKSFootGeometry φ hφ (h j) hac (t,x) +
      (deriv (physicalKSHeightGap φ hφ (h j) t) x)^2/2)
    (∫ t in a..c,
        (∫ x in l..r, -(deriv (deriv (Y t)) x + A t x ^ 2 * Y t x)^2 +
          (2*A t x*deriv (Y t) x+deriv (A t) x*Y t x)^2 +
          (deriv (Y t) x)^2-(A t x*Y t x)^2) +
        (∫ x in l..r, (deriv (U t) x/2-M t x)*(Y t x)^2) +
        (∫ x in l..r, Q t x*R t x)) =
      ∫ x in l..r, (Y c x)^2/2-(Y a x)^2/2 := by
  dsimp only
  let a := (s : ℝ)+(a₀ : ℝ)
  let c := (s : ℝ)+(c₀ : ℝ)
  have hac : a ≤ c := add_le_add (le_refl _) hac₀
  have ha : 0 < a := add_pos_of_pos_of_nonneg hs a₀.property.1
  let rect := Icc a c ×ˢ Icc l r
  let B := fun t x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
  let U := physicalKSHeightSlope φ hφ
  let κ := centeredLinearizedHeightKernel ρ
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P κ
  let W := fun t x => χ x*V t x
  let Y := fun t x => Real.exp (-B t x)*W t x
  let Q := fun t x => Real.exp (-B t x)*Y t x
  let A := fun t => deriv (B t)
  let z := fun t y => ((h1D1 (P (Set.projIcc 0 (T : ℝ) T.property (t-s)))) y).re
  let R := fun t x => χ x*centeredLinearizedHeightDriftError ρ (U t) (z t) x +
    linearizedHeightCutoffSource χ (V t) (U t) x
  let M := fun t x => ∑ j, (θ j/2)*(physicalKSHeightLinearTerm φ hφ t x -
    physicalKSFootError φ hφ (h j) hac (t,x) + physicalKSFootGeometry φ hφ (h j) hac (t,x) +
    (deriv (physicalKSHeightGap φ hφ (h j) t) x)^2/2)
  let S := fun t x => χ x*(linearizedHeightWeakRHS φ hφ s T P (κ x) (t-s)).re
  let F := fun p : ℝ × ℝ => Q p.1 p.2*S p.1 p.2+
    (U p.1 p.2*A p.1 p.2-M p.1 p.2)*(Y p.1 p.2)^2
  have hMs : BoundedMeasurableOnRect rect (Function.uncurry M) := by
    apply boundedMeasurableOnRect_fin_sum
    intro j
    obtain ⟨_,_,hd,he,hec,hG⟩ :=
      physicalKSHeightGap_rectangle_fields φ hφ (c := l) (d := r) (hh j) ha hac
    exact ((BoundedMeasurableOnRect.const (θ j/2)).mul
      (((he.sub hec).add hG).add ((hd.mul hd).mul (BoundedMeasurableOnRect.const (1/2))))).congr
        (fun p _ => by dsimp only [Pi.mul_apply,Function.uncurry,F,Q]; ring)
  have hAs : BoundedMeasurableOnRect rect (Function.uncurry A) := by
    refine (boundedMeasurableOnRect_fin_sum rect (fun j p => θ j/2*deriv (physicalKSHeightGap φ hφ (h j) p.1) p.2)
      (fun j => ?_)).congr ?_
    · obtain ⟨_,_,hd,_,_,_⟩ :=
        physicalKSHeightGap_rectangle_fields φ hφ (c := l) (d := r) (hh j) ha hac
      exact (BoundedMeasurableOnRect.const (θ j/2)).mul hd
    · intro p hp
      have hA := (physicalKSLayerWeight_spatial φ hφ h θ hh (ha.trans_le hp.1.1)).2.1 p.2
      change A p.1 p.2 =
        ∑ j, deriv (physicalKSHeightWeight φ hφ (h j) (θ j) p.1) p.2 at hA
      change _ = A p.1 p.2
      rw [hA]
      apply Finset.sum_congr rfl
      intro j _
      exact (deriv_const_mul_field (v := physicalKSHeightGap φ hφ (h j) p.1) (x := p.2) (θ j/2)).symm
  let δ := timeNNReal a₀
  obtain ⟨hV,hRHS⟩ := hP.regularized_kernel_joint_continuity φ hφ s T δ hs ha₀
    a₀.property.2 P₀ P ρ hcρ hρ hlr
  have hsub : rect ⊆ Icc ((s : ℝ)+(δ : ℝ)) ((s : ℝ)+(T : ℝ)) ×ˢ Icc l r :=
    fun p hp => ⟨⟨hp.1.1,hp.1.2.trans (add_le_add (le_refl _) c₀.property.2)⟩,hp.2⟩
  have hχc : Continuous (fun p : ℝ × ℝ => χ p.2) := hχ.continuous.comp continuous_snd
  have hWs : ContinuousOn (Function.uncurry W) rect := hχc.continuousOn.mul (hV.mono hsub)
  have hSs : ContinuousOn (Function.uncurry S) rect := hχc.continuousOn.mul (hRHS.mono hsub)
  have hPos : rect ⊆ Ioi (0 : ℝ) ×ˢ univ := fun _ p => ⟨ha.trans_le p.1.1,mem_univ _⟩
  have hBs : ContinuousOn (Function.uncurry B) rect := by
    apply continuousOn_finsetSum
    intro j _
    exact continuousOn_const.mul ((physicalKSHeightGap_continuousOn_positive φ hφ (hh j)).mono hPos)
  have hExp : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-B p.1 p.2)) rect :=
    Real.continuous_exp.comp_continuousOn hBs.neg
  have hYs : ContinuousOn (Function.uncurry Y) rect := hExp.mul hWs
  have hUs : ContinuousOn (Function.uncurry U) rect := by
    exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ 1 (by norm_num)))).mono hPos
  have hss (G : ℝ × ℝ → ℝ) (hG : ContinuousOn G rect) : BoundedMeasurableOnRect rect G :=
    boundedMeasurableOnRect_of_continuousOn hac hlr G hG
  have hF : BoundedMeasurableOnRect rect F :=
    ((hss _ (hExp.mul hYs)).mul (hss _ hSs)).add
      (((hss _ hUs).mul hAs).sub hMs |>.mul ((hss _ hYs).mul (hss _ hYs))) |>.congr
        (fun p _ => by dsimp only [Pi.mul_apply,Function.uncurry,F,Q]; ring)
  have hFi : Integrable F ((volume.restrict (Ioc a c)).prod (volume.restrict (Ioc l r))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hF.integrableOn (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  apply linearizedHeight_rectangle_trace_from_slices hac hlr F _ _ hFi
  · filter_upwards [physicalKSLayerWeight_regularized_material_time_traces φ hφ s T P₀ P κ
      h θ hh ha hac] with x hx
    let Y₀ := fun t => Real.exp (-B t x)*V t x
    let f₀ := fun t => Real.exp (-B t x)*Y₀ t*(linearizedHeightWeakRHS φ hφ s T P (κ x) (t-s)).re+
      (U t x*A t x-M t x)*(Y₀ t)^2
    have he (t : ℝ) : F (t,x) = (χ x)^2*f₀ t := by dsimp only [F,Q,S,Y,Y₀,W,f₀]; ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, (show (∫ t in a..c, f₀ t) = _ from hx.2)]
    dsimp only [Y,W,Y₀]
    ring
  · apply Eventually.of_forall
    intro t htI
    let v : TimeInterval T := ⟨t-s,by linarith only [htI.1,a₀.property.1],by linarith only [htI.2,c₀.property.2]⟩
    have hv : (s : ℝ)+(v : ℝ) = t := add_sub_cancel (s : ℝ) t
    have hp : Set.projIcc 0 (T : ℝ) T.property (t-s) = v :=
      Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property v.property
    have htt := ha.trans htI.1
    have hVc : ContDiff ℝ 4 (V t) := hv ▸ hP.regularizedValue_contDiff_four φ hφ s T P₀ P ρ hcρ v
    have hWc : ContDiff ℝ 4 (W t) := hχ.mul hVc
    have hWd (x : ℝ) (hx : χ x = 0) (hdx : deriv χ x = 0) : deriv (W t) x = 0 := by
      exact ((hχ.differentiable (by norm_num) x).hasDerivAt.mul
        (hVc.differentiable (by norm_num) x).hasDerivAt).deriv.trans (by simp [hx,hdx])
    have hPhys₀ := (globalHeightRepresentativeTime_spatial_and_timePDE φ hφ t htt).1
    have hPhys : ContDiff ℝ 3 (deriv (fun x => globalHeightRepresentativeTime φ hφ t x)) := hPhys₀.deriv'
    have hU₁ : ContDiff ℝ 1 (U t) := by
      unfold U physicalKSHeightSlope
      rw [iteratedDeriv_one]
      exact contDiff_const.mul (Complex.reCLM.contDiff.comp (hPhys.of_le (by norm_num)))
    obtain ⟨hb,_,K,hA⟩ := physicalKSLayerWeight_spatial φ hφ h θ hh htt
    have hsI := (hss _ hSs).intervalIntegrable_slice hlr (fun x hx => ⟨⟨htI.1.le,htI.2.le⟩,hx⟩)
    have hmI := hMs.intervalIntegrable_slice hlr (fun x hx => ⟨⟨htI.1.le,htI.2.le⟩,hx⟩)
    have hpair := weak_joint_weight_cutoff_spatial_pairing (B t) (U t) (W t) (S t) (M t)
      (K := K) hb hA hU₁ hWc l r (by simp [W,hl]) (by simp [W,hr]) (hWd _ hl hdl) (hWd _ hr hdr) hsI hmI
    refine hpair.trans ?_
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    have hCut := hP.regularized_cutoff_RHS φ hφ s T hs P₀ P ρ hcρ hρ χ hχ v x
    dsimp only at hCut
    rw [hv] at hCut
    change Q t x * (S t x - ((-iteratedDeriv 4 (W t) x - iteratedDeriv 2 (W t) x) -
      U t x * deriv (W t) x)) = Q t x * R t x
    have hsEval : S t x = χ x*(linearizedHeightWeakRHS φ hφ s T P (κ x) v).re := rfl
    have hzEval : z t = fun y => ((h1D1 (P v)) y).re :=
      congrArg (fun q : TimeInterval T => fun y => ((h1D1 (P q)) y).re) hp
    rw [hsEval,hCut]
    dsimp only [R]
    rw [hzEval]
    ring



end KS.Stability