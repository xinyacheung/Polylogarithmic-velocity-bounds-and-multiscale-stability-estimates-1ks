import KS.Stability.Clamped.StrongInitial
import KS.Stability.Clamped.DistributionalCurvature
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0}

/-- Same weakly continuous primitiv​e and spacetime curvature. Testing the
zero extension against arbitrary spatial endpoint traces retains the two
clamped conditions at both moving walls. -/
structure ClampedEvolution (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T,ℝ)) (v e M : ℝ) (f : CellL2) where
  path : TimeInterval T → CellL2
  curvature : TimeL2 T
  initial : path ⟨0,le_rfl,T.property⟩=f
  initialContinuous : ContinuousAt path ⟨0,le_rfl,T.property⟩
  weakContinuous : ∀ x : CellL2,Continuous (fun t => inner ℝ (path t) x)
  bound : ∀ t,‖path t‖ ≤ Real.sqrt (Real.exp ((1+M)*t.val)*‖f‖^2)
  curvatureBound : ‖curvature‖ ≤ Real.sqrt ((‖d‖+1)^4*Real.exp (max (1+M) 0*T.val)*‖f‖^2)
  curvatureIdentity : ∀ (g : TimeInterval T → ℝ → ℝ) (G D : C(TimeInterval T,CellL2)),
    (∀ t,ContDiff ℝ 2 (g t)) → (∀ t,(G t : ℝ → ℝ) =ᵐ[cellMeasure] g t) →
    (∀ t,(D t : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 (g t)) →
    inner ℝ curvature (timeLift G) = ∫ r in (0:ℝ)..T.val,
      inner ℝ (path (projIcc 0 T.val T.property r)) (D (projIcc 0 T.val T.property r))
  equation : ∀ (x : CellL2) (g : ℝ → ℝ),ClampedRep x g → ContDiff ℝ 4 g →
    ∃ G : C(TimeInterval T,CellL2),
      (∀ t,(G t : ℝ → ℝ) =ᵐ[cellMeasure] pulledAdjoint (l t) (d t) v e (physicalKSHeightSlope φ hφ (s+t.val)) g) ∧
      ∀ t : TimeInterval T, inner ℝ (path t) x-inner ℝ f x =
        ∫ r in (0:ℝ)..t.val,inner ℝ (path (projIcc 0 T.val T.property r)) (G (projIcc 0 T.val T.property r))

theorem actual_clamped_energy_solution (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (hM : ∀ t : TimeInterval T,∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y) ≤ M) (f : CellL2) :
    Nonempty (ClampedEvolution φ hφ s l d v e M f) := by
  obtain ⟨A⟩ := clamped_approximation_exists φ hφ s hs l d hd v e M hM f
  obtain ⟨hw,heq⟩ := clamped_trace_laws φ hφ s hs l d hd v e M f A
  obtain ⟨Z,hZ,hId⟩ := clamped_distributional_curvature φ hφ s hs l d hd v e M f A
  exact ⟨⟨A.trace,Z,A.initial,strong_initial_trace A.trace f (1+M) A.initial A.bound (hw f),
    hw,A.bound,hZ,hId,heq⟩⟩

noncomputable def affineWall (T : ℝ≥0) (p v : ℝ) : C(TimeInterval T,ℝ) :=
  ⟨fun t => p+v*t.val,continuous_const.add (continuous_const.mul continuous_subtype_val)⟩

theorem affine_clamped_evolution (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (left width v e M : ℝ)
    (hd : ∀ t : TimeInterval T,0 < width+e*t.val)
    (hM : ∀ t : TimeInterval T,∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) ((left+v*t.val)+(width+e*t.val)*y) ≤ M) :
    ∀ f : CellL2,Nonempty (ClampedEvolution φ hφ s (affineWall T left v)
      (affineWall T width e) v e M f) :=
  actual_clamped_energy_solution φ hφ s hs _ _ hd v e M hM

end KS.Stability