import KS.Stability.Clamped.ReverseUniformWeak
import KS.Stability.Clamped.IntegralLimit
import KS.Stability.Clamped.ReverseCurvature
import KS.Stability.Clamped.ZeroExtension
open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0}

theorem reverse_distributional_curvature (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (f : CellL2)
    (A : ReverseApproximation d hd (pulledPhysicalSlope φ hφ s hs l d) v e M f) :
    ∃ Z : TimeL2 T,‖Z‖ ≤ Real.sqrt ((‖d‖+1)^4*Real.exp (max (1+M) 0*T.val)*‖f‖^2) ∧
      ∀ (g : TimeInterval T → ℝ → ℝ) (G D : C(TimeInterval T,CellL2)),
      (∀ t,ContDiff ℝ 2 (g t)) → (∀ t,(G t : ℝ → ℝ) =ᵐ[cellMeasure] g t) →
      (∀ t,(D t : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 (g t)) →
      inner ℝ Z (timeLift G) = ∫ r in (0:ℝ)..T.val,
        inner ℝ (A.trace (projIcc 0 T.val T.property r)) (D (projIcc 0 T.val T.property r)) := by
  obtain ⟨V,Z,hV,hZ,hw⟩ := A.weak_curvature
  refine ⟨Z,hZ,fun g G D hg hG hD => ?_⟩
  let L : Filter TestFamily := testFilter
  let P := fun S (t : TimeInterval T) => (A.sectionPath S).path t.val
  have hP (S : TestFamily) : Continuous (P S) := by
    let B := A.sectionPath S
    have H (i : Fin B.n) : Continuous (fun t : TimeInterval T => B.X t.val i) :=
      continuous_iff_continuousAt.mpr (fun t => (A.ode S t i).continuousAt.comp continuous_subtype_val.continuousAt)
    exact continuous_finsetSum _ (fun i _ => (H i).smul continuous_const)
  have unif : TendstoUniformly (fun S t => inner ℝ (P S t) (D t)) (fun t => inner ℝ (A.trace t) (D t)) L := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [reverse_uniform_weak φ hφ s hs l d hd v e M f A (range D) (isCompact_range D.continuous) ε hε] with S hS
    intro t; simpa only [Real.dist_eq,abs_sub_comm,P] using hS t (D t) (mem_range_self t)
  let t₁ : TimeInterval T := ⟨T.val,T.property,le_rfl⟩
  have h := (uniform_interval_integrals L _ _ (fun S => (hP S).inner (𝕜 := ℝ) D.continuous) unif).2 t₁
  apply tendsto_nhds_unique (hw (timeLift G))
  apply h.congr'
  apply Eventually.of_forall
  intro S
  refine Eq.trans ?_ (time_inner (V S) G).symm
  apply intervalIntegral.integral_congr
  intro r _
  let t := projIcc 0 T.val T.property r
  exact (section_curvature_test (A.sectionPath S) t (V S t) (G t) (D t) (g t) (hg t) (hV S t) (hG t) (hD t)).symm

end KS.Stability