import KS.Stability.Clamped.ReverseUniformWeak
import KS.Stability.Clamped.IntegralLimit
open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0}

theorem reverse_trace_laws (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (f : CellL2)
    (A : ReverseApproximation d hd (pulledPhysicalSlope φ hφ s hs l d) v e M f) :
      (∀ x : CellL2,Continuous (fun t => inner ℝ (A.trace t) x)) ∧
      ∀ (x : CellL2) (g : ℝ → ℝ),ClampedRep x g → ContDiff ℝ 4 g →
      ∃ G : C(TimeInterval T,CellL2),
        (∀ t,(G t : ℝ → ℝ) =ᵐ[cellMeasure] pulledPrimal (l (timeReverse T t)) (d (timeReverse T t)) v e (physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)) g) ∧
        ∀ t : TimeInterval T, inner ℝ (A.trace t) x-inner ℝ f x =
          ∫ r in (0:ℝ)..t.val,inner ℝ (A.trace (projIcc 0 T.val T.property r)) (G (projIcc 0 T.val T.property r)) := by
  let L : Filter TestFamily := testFilter
  let θ := projIcc 0 T.val T.property
  let P := fun S (t : TimeInterval T) => (A.sectionPath S).path t.val
  have hP (S : TestFamily) : Continuous (P S) := by
    let B := A.sectionPath S
    have H (i : Fin B.n) : Continuous (fun t : TimeInterval T => B.X t.val i) :=
      continuous_iff_continuousAt.mpr (fun t => (A.ode S t i).continuousAt.comp continuous_subtype_val.continuousAt)
    exact continuous_finsetSum _ (fun i _ => (H i).smul continuous_const)
  have unif (G : C(TimeInterval T,CellL2)) : TendstoUniformly
      (fun S t => inner ℝ (P S t) (G t)) (fun t => inner ℝ (A.trace t) (G t)) L := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [reverse_uniform_weak φ hφ s hs l d hd v e M f A (range G) (isCompact_range G.continuous) ε hε] with S hS
    intro t; simpa only [Real.dist_eq,abs_sub_comm,P] using hS t (G t) (mem_range_self t)
  refine ⟨fun x => ?_,?_⟩
  · let G : C(TimeInterval T,CellL2) := ContinuousMap.const _ x
    exact (unif G).continuous (Eventually.of_forall (fun S => (hP S).inner (𝕜 := ℝ) G.continuous)).frequently
  intro x g rep hg
  obtain ⟨G₀,hG₀⟩ := actual_primal_curve φ hφ s hs l d hd v e g hg
  let G := G₀.comp (timeReverse T)
  have hG (t : TimeInterval T) : (G t : ℝ → ℝ) =ᵐ[cellMeasure]
      pulledPrimal (l (timeReverse T t)) (d (timeReverse T t)) v e
        (physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)) g := hG₀ (timeReverse T t)
  refine ⟨G,hG,fun t => ?_⟩
  have integ := (uniform_interval_integrals L _ _ (fun S => (hP S).inner (𝕜 := ℝ) G.continuous) (unif G)).2 t
  let t₀ : TimeInterval T := ⟨0,le_rfl,T.property⟩
  have start := A.weak t₀ x
  rw [A.initial] at start
  have he := (A.weak t x).sub start
  apply tendsto_nhds_unique he
  apply integ.congr'
  filter_upwards [reverse_section_test_derivative φ hφ s hs l A x g rep hg G hG] with S hS
  have hc := ((hP S).inner (𝕜 := ℝ) G.continuous).comp (continuous_projIcc (h := T.property))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => inner ℝ ((A.sectionPath S).path r) x)
  · intro r hr
    rw [uIcc_of_le t.property.1] at hr
    have hrT : r ∈ Icc 0 T.val := ⟨hr.1,hr.2.trans t.property.2⟩
    rw [projIcc_of_mem T.property hrT]
    exact hS ⟨r,hrT⟩
  · exact hc.intervalIntegrable (μ := volume) 0 t.val

theorem reverse_age_weak_evolution (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (hM : ∀ t : TimeInterval T,∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y) ≤ M) (f : CellL2) :
    ∃ W : TimeInterval T → CellL2, W ⟨0,le_rfl,T.property⟩=f ∧
      (∀ t,‖W t‖ ≤ Real.sqrt (Real.exp ((1+M)*t.val)*‖f‖^2)) ∧
      (∀ x : CellL2,Continuous (fun t => inner ℝ (W t) x)) ∧
      ∀ (x : CellL2) (g : ℝ → ℝ),ClampedRep x g → ContDiff ℝ 4 g →
      ∃ G : C(TimeInterval T,CellL2),
        (∀ t,(G t : ℝ → ℝ) =ᵐ[cellMeasure] pulledPrimal (l (timeReverse T t)) (d (timeReverse T t)) v e (physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)) g) ∧
        ∀ t : TimeInterval T, inner ℝ (W t) x-inner ℝ f x =
          ∫ r in (0:ℝ)..t.val,inner ℝ (W (projIcc 0 T.val T.property r)) (G (projIcc 0 T.val T.property r)) := by
  obtain ⟨A⟩ := reverse_approximation_exists φ hφ s hs l d hd v e M hM f
  exact ⟨A.trace,A.initial,A.bound,reverse_trace_laws φ hφ s hs l d hd v e M f A⟩

end KS.Stability