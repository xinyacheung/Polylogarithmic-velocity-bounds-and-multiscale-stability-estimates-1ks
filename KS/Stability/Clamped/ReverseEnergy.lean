import KS.Stability.Clamped.ReverseTraceLaws
import KS.Stability.Clamped.ReverseDistributionalCurvature
import KS.Stability.Clamped.StrongInitial
import KS.Stability.PhysicalSpace.ActualClampedEnergySolution
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0}

/-- The path and its distributional curvature are stored in terminal age.
`physicalPath` below is the same path in original physical time. -/
structure ReverseClampedEvolution
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T, ℝ)) (v e M : ℝ) (g : CellL2) where
  agePath : TimeInterval T → CellL2
  ageCurvature : TimeL2 T
  terminal : agePath ⟨0, le_rfl, T.property⟩ = g
  terminalContinuous : ContinuousAt agePath ⟨0, le_rfl, T.property⟩
  weakContinuous : ∀ x : CellL2, Continuous (fun t => inner ℝ (agePath t) x)
  bound : ∀ t, ‖agePath t‖ ≤ Real.sqrt (Real.exp ((1+M)*t.val) * ‖g‖^2)
  curvatureBound : ‖ageCurvature‖ ≤
    Real.sqrt ((‖d‖+1)^4 * Real.exp (max (1+M) 0*T.val) * ‖g‖^2)
  curvatureIdentity : ∀ (f : TimeInterval T → ℝ → ℝ) (F D : C(TimeInterval T, CellL2)),
    (∀ t, ContDiff ℝ 2 (f t)) →
    (∀ t, (F t : ℝ → ℝ) =ᵐ[cellMeasure] f t) →
    (∀ t, (D t : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 (f t)) →
    inner ℝ ageCurvature (timeLift F) = ∫ r in (0:ℝ)..T.val,
      inner ℝ (agePath (projIcc 0 T.val T.property r)) (D (projIcc 0 T.val T.property r))
  equation : ∀ (x : CellL2) (f : ℝ → ℝ), ClampedRep x f → ContDiff ℝ 4 f →
    ∃ G : C(TimeInterval T, CellL2),
      (∀ t, (G t : ℝ → ℝ) =ᵐ[cellMeasure]
        pulledPrimal (l (timeReverse T t)) (d (timeReverse T t)) v e
          (physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)) f) ∧
      ∀ t : TimeInterval T, inner ℝ (agePath t) x - inner ℝ g x =
        ∫ r in (0:ℝ)..t.val,
          inner ℝ (agePath (projIcc 0 T.val T.property r)) (G (projIcc 0 T.val T.property r))

theorem reverse_clamped_energy_solution
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (v e M : ℝ) (hM : ∀ t : TimeInterval T, ∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y) ≤ M)
    (g : CellL2) : Nonempty (ReverseClampedEvolution φ hφ s l d v e M g) := by
  obtain ⟨A⟩ := reverse_approximation_exists φ hφ s hs l d hd v e M hM g
  obtain ⟨hw, heq⟩ := reverse_trace_laws φ hφ s hs l d hd v e M g A
  obtain ⟨Z, hZ, hId⟩ := reverse_distributional_curvature φ hφ s hs l d hd v e M g A
  exact ⟨⟨A.trace, Z, A.initial,
    strong_initial_trace A.trace g (1+M) A.initial A.bound (hw g),
    hw, A.bound, hZ, hId, heq⟩⟩

theorem reverse_time_twice (t : TimeInterval T) :
    timeReverse T (timeReverse T t) = t :=
  Subtype.ext (by change T.val - (T.val-t.val) = t.val; ring)

/-- Here the supplied transport velocities are literally the derivatives
of the two affine wall paths. -/
theorem reverse_affine_clamped_evolution
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (left width v e M : ℝ)
    (hd : ∀ t : TimeInterval T, 0 < width+e*t.val)
    (hM : ∀ t : TimeInterval T, ∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) ((left+v*t.val)+(width+e*t.val)*y) ≤ M) :
    ∀ g : CellL2,
      Nonempty (ReverseClampedEvolution φ hφ s (affineWall T left v)
        (affineWall T width e) v e M g) :=
  reverse_clamped_energy_solution φ hφ s hs _ _ hd v e M hM

def ReverseClampedEvolution.physicalPath
    {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ} {s : ℝ}
    {l d : C(TimeInterval T, ℝ)} {v e M : ℝ} {g : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M g) (t : TimeInterval T) : CellL2 :=
  W.agePath (timeReverse T t)

theorem ReverseClampedEvolution.physical_terminal
    {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ} {s : ℝ}
    {l d : C(TimeInterval T, ℝ)} {v e M : ℝ} {g : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M g) :
    W.physicalPath ⟨T.val, T.property, le_rfl⟩ = g := by
  change W.agePath (timeReverse T ⟨T.val, T.property, le_rfl⟩) = g
  rw [show timeReverse T ⟨T.val, T.property, le_rfl⟩ = ⟨0, le_rfl, T.property⟩ from
    Subtype.ext (sub_self T.val)]
  exact W.terminal

theorem ReverseClampedEvolution.physical_bound
    {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ} {s : ℝ}
    {l d : C(TimeInterval T, ℝ)} {v e M : ℝ} {g : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M g) (t : TimeInterval T) :
    ‖W.physicalPath t‖ ≤ Real.sqrt (Real.exp ((1+M)*(T.val-t.val)) * ‖g‖^2) :=
  W.bound (timeReverse T t)

theorem ReverseClampedEvolution.physical_weakContinuous
    {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ} {s : ℝ}
    {l d : C(TimeInterval T, ℝ)} {v e M : ℝ} {g : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M g) (x : CellL2) :
    Continuous (fun t => inner ℝ (W.physicalPath t) x) :=
  (W.weakContinuous x).comp (timeReverse T).continuous

theorem ReverseClampedEvolution.physical_terminalContinuous
    {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ} {s : ℝ}
    {l d : C(TimeInterval T, ℝ)} {v e M : ℝ} {g : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M g) :
    ContinuousAt W.physicalPath ⟨T.val, T.property, le_rfl⟩ := by
  have hz : timeReverse T ⟨T.val, T.property, le_rfl⟩ = ⟨0, le_rfl, T.property⟩ :=
    Subtype.ext (sub_self T.val)
  exact (show ContinuousAt W.agePath (timeReverse T ⟨T.val, T.property, le_rfl⟩) from
    hz.symm ▸ W.terminalContinuous).comp (timeReverse T).continuous.continuousAt

/-- Written in original physical time, the integral is parametrized by
terminal age. Its upper limit is precisely T-t; there is no initial datum at t=0. -/
theorem ReverseClampedEvolution.physical_equation
    {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ} {s : ℝ}
    {l d : C(TimeInterval T, ℝ)} {v e M : ℝ} {g : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (x : CellL2) (f : ℝ → ℝ) (hf : ClampedRep x f) (hf4 : ContDiff ℝ 4 f) :
    ∃ G : C(TimeInterval T, CellL2),
      (∀ t, (G t : ℝ → ℝ) =ᵐ[cellMeasure]
        pulledPrimal (l t) (d t) v e (physicalKSHeightSlope φ hφ (s+t.val)) f) ∧
      ∀ t : TimeInterval T, inner ℝ (W.physicalPath t) x - inner ℝ g x =
        ∫ r in (0:ℝ)..(T.val-t.val),
          inner ℝ (W.physicalPath (timeReverse T (projIcc 0 T.val T.property r)))
            (G (timeReverse T (projIcc 0 T.val T.property r))) := by
  obtain ⟨G, hG, H⟩ := W.equation x f hf hf4
  refine ⟨G.comp (timeReverse T), fun t => ?_, fun t => ?_⟩
  · simpa only [ContinuousMap.comp_apply, reverse_time_twice] using hG (timeReverse T t)
  · have Ht := H (timeReverse T t)
    change inner ℝ (W.physicalPath t) x - inner ℝ g x =
      ∫ r in (0:ℝ)..(T.val-t.val),
        inner ℝ (W.agePath (projIcc 0 T.val T.property r)) (G (projIcc 0 T.val T.property r)) at Ht
    refine Ht.trans (intervalIntegral.integral_congr (fun r _ => ?_))
    change inner ℝ (W.agePath (projIcc 0 T.val T.property r)) (G (projIcc 0 T.val T.property r)) =
      inner ℝ (W.agePath (timeReverse T (timeReverse T (projIcc 0 T.val T.property r))))
        (G (timeReverse T (timeReverse T (projIcc 0 T.val T.property r))))
    exact congrArg (fun u : TimeInterval T => inner ℝ (W.agePath u) (G u))
      (reverse_time_twice (projIcc 0 T.val T.property r)).symm

end KS.Stability
