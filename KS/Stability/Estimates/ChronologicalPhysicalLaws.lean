import KS.Stability.Estimates.ChronologicalForces
import KS.Stability.Estimates.ChronologicalReverseJet
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem forward_chronological_form (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ) (f : CellL2)
    (W : ClampedEvolution φ hφ s l d v e M f) (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y= -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t)) :
    let F := globalOperatorForce (explicitCurvatureTimeGenerator d hd b c) W.curvature
    let Z := timeExtend W.curvature
    let θ := projIcc 0 T.val T.property
    (∀ t u : TimeInterval T,cellResolventD2 (W.path u-W.path t)=∫ r in t.val..u.val,F r) ∧
    ∀ᵐ r ∂timeMeasure T,∀ p dp h : CellL2,CellZeroTraceJet p dp h →
      inner ℝ (F r) h=(-(d (θ r))⁻¹^4)*inner ℝ (Z r) h+inner ℝ (W.path (θ r))
        ((-(d (θ r))⁻¹^2) • h+cellMultiplication (b (θ r)) dp+cellMultiplication (c (θ r)) p) := by
  intro F Z θ
  have H := forward_physical_jet_bilinear_time_law φ hφ s l d hd v e M f W b c hc
  refine ⟨global_force_increment _ _ _ _ H.2.1,?_⟩
  filter_upwards [H.2.2,global_operator_force_ae (explicitCurvatureTimeGenerator d hd b c) W.curvature,
    time_extend_restrict W.curvature] with r hr hF hZ
  intro p dp h Hj
  change F r=_ at hF
  change Z r=_ at hZ
  rw [hF,hZ]; exact hr p dp h Hj

theorem reverse_chronological_form (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ) (g : CellL2)
    (V : ReverseClampedEvolution φ hφ s l d v e M g) (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t))) :
    let B := explicitCurvatureTimeGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t)) b c
    let G := timeReflection T.val (globalOperatorForce B V.ageCurvature)
    let Z := timeReflection T.val (timeExtend V.ageCurvature)
    let θ := projIcc 0 T.val T.property
    (∀ t u : TimeInterval T,cellResolventD2 (V.physicalPath u-V.physicalPath t)=-(∫ r in t.val..u.val,G r)) ∧
    ∀ᵐ r ∂timeMeasure T,∀ p dp h : CellL2,CellZeroTraceJet p dp h →
      inner ℝ (G r) h=(-(d (θ r))⁻¹^4)*inner ℝ (Z r) h+inner ℝ (V.physicalPath (θ r))
        ((-(d (θ r))⁻¹^2) • h+cellMultiplication (b (timeReverse T (θ r))) dp+
          cellMultiplication (c (timeReverse T (θ r))) p) := by
  intro B G Z θ
  have H := reverse_physical_jet_bilinear_time_law φ hφ s l d hd v e M g V b c hc
  refine ⟨global_reverse_force_increment B _ _ _ H.2.1,?_⟩
  have gref := ae_restrict_of_ae (μ := volume) (s := Ioc (0:ℝ) T.val)
    (time_reflection_ae T.val (globalOperatorForce B V.ageCurvature))
  have zref := ae_restrict_of_ae (μ := volume) (s := Ioc (0:ℝ) T.val)
    (time_reflection_ae T.val (timeExtend V.ageCurvature))
  filter_upwards [time_slab_reflect_ae H.2.2,gref,zref,
    time_slab_reflect_ae (global_operator_force_ae B V.ageCurvature),
    time_slab_reflect_ae (time_extend_restrict V.ageCurvature),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T.val))] with r hr hG hZ hGr hZr hi
  have hθ : θ (T.val-r)=timeReverse T (θ r) := by
    have I := mem_Icc_of_Ioc hi
    have J : T.val-r ∈ Icc (0:ℝ) T.val := ⟨sub_nonneg.mpr hi.2,sub_le_self _ hi.1.le⟩
    dsimp only [θ]
    rw [projIcc_of_mem T.property J,projIcc_of_mem T.property I]; rfl
  intro p dp h Hj
  change G r=_ at hG
  change Z r=_ at hZ
  rw [hG,hGr,hZ,hZr]
  have K := hr p dp h Hj
  change inner ℝ (B (θ (T.val-r)) (V.ageCurvature (T.val-r))) h =
    (-(d (timeReverse T (θ (T.val-r))))⁻¹^4)*inner ℝ (V.ageCurvature (T.val-r)) h +
    inner ℝ (V.agePath (θ (T.val-r))) ((-(d (timeReverse T (θ (T.val-r))))⁻¹^2) • h +
      cellMultiplication (b (θ (T.val-r))) dp+cellMultiplication (c (θ (T.val-r))) p) at K
  rw [hθ,reverse_time_twice (θ r)] at K
  change inner ℝ (B (θ (T.val-r)) _) h=_
  rw [hθ]; exact K
end KS.Stability