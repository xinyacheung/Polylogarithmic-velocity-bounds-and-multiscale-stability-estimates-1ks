module

public import KS.Foundations.RepresentativeSpatialDerivative
public import KS.Regularity.HeightPointwiseTime
import Mathlib.Tactic.IntervalCases

/-! # Spatial regularity and the pointwise equation for the original height -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BoundedContinuousFunction NNReal Topology

namespace KS

/-- The four spatial derivatives of the original height on the closed positive tail. -/
theorem heightRepresentative_spatialDerivatives_on_tail (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ)
    (s : Set.Icc (b : ℝ) (T : ℝ)) :
    let u := heightSlopeTrajectory T Φ
    let U := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u
    let V := mildD2H2Trajectory 0 b T hb hbT (h1D1 φ₀) u
    let a := (h1Representative (Φ (includeTimeIntervalFrom b T s)) : ℝ → ℂ)
    ContDiff ℝ 4 a ∧ ∀ x : ℝ,
      iteratedDeriv 1 a x = h2Representative0 (U s) x ∧
      iteratedDeriv 2 a x = h2Representative1 (U s) x ∧
      iteratedDeriv 3 a x = h2Representative0 (V s) x ∧
      iteratedDeriv 4 a x = h2Representative1 (V s) x := by
  let u := heightSlopeTrajectory T Φ
  let U := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u
  let V := mildD2H2Trajectory 0 b T hb hbT (h1D1 φ₀) u
  let A := Φ (includeTimeIntervalFrom b T s)
  let a : ℝ → ℂ := h1Representative A
  have hu := heightSlope_mild_of_schwartzIntegral T φ₀ Φ hWP
  have hU : h2ToL2 (U s) = h1D1 A :=
    h2ToL2_mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u hu s
  have hV : h2ToL2 (V s) = h2D2 (U s) :=
    h2ToL2_mildD2H2Trajectory 0 b T hb hbT (h1D1 φ₀) u hu s
  have h₁ := hasDerivAt_h1Representative_of_h2ToL2_eq_h1D1 A (U s) hU
  have h₂ := hasDerivAt_h2Representative0 (U s)
  have h₃ := hasDerivAt_h2Representative1_of_h2ToL2_eq_h2D2 (U s) (V s) hV
  have h₄ := hasDerivAt_h2Representative0 (V s)
  have hi₁ : iteratedDeriv 1 a = (h2Representative0 (U s) : ℝ → ℂ) := by
    change iteratedDeriv (0 + 1) a = _
    rw [iteratedDeriv_succ, iteratedDeriv_zero]
    exact funext fun x => (h₁ x).deriv
  have hi₂ : iteratedDeriv 2 a = (h2Representative1 (U s) : ℝ → ℂ) := by
    change iteratedDeriv (1 + 1) a = _
    rw [iteratedDeriv_succ, hi₁]
    exact funext fun x => (h₂ x).deriv
  have hi₃ : iteratedDeriv 3 a = (h2Representative0 (V s) : ℝ → ℂ) := by
    change iteratedDeriv (2 + 1) a = _
    rw [iteratedDeriv_succ, hi₂]
    exact funext fun x => (h₃ x).deriv
  have hi₄ : iteratedDeriv 4 a = (h2Representative1 (V s) : ℝ → ℂ) := by
    change iteratedDeriv (3 + 1) a = _
    rw [iteratedDeriv_succ, hi₃]
    exact funext fun x => (h₄ x).deriv
  have hC : ContDiff ℝ 4 a := by
    apply (contDiff_iff_iteratedDeriv (n := (4 : ℕ∞))).mpr
    constructor
    · intro n hn
      have hle : n ≤ 4 := by exact_mod_cast hn
      interval_cases n
      · rw [iteratedDeriv_zero]
        exact (h1Representative A).continuous
      · rw [hi₁]
        exact (h2Representative0 (U s)).continuous
      · rw [hi₂]
        exact (h2Representative1 (U s)).continuous
      · rw [hi₃]
        exact (h2Representative0 (V s)).continuous
      · rw [hi₄]
        exact (h2Representative1 (V s)).continuous
    · intro n hn
      have hlt : n < 4 := by exact_mod_cast hn
      interval_cases n
      · rw [iteratedDeriv_zero]
        exact fun x => (h₁ x).differentiableAt
      · rw [hi₁]
        exact fun x => (h₂ x).differentiableAt
      · rw [hi₂]
        exact fun x => (h₃ x).differentiableAt
      · rw [hi₃]
        exact fun x => (h₄ x).differentiableAt
  exact ⟨hC, fun x => ⟨congrFun hi₁ x, congrFun hi₂ x, congrFun hi₃ x, congrFun hi₄ x⟩⟩

theorem heightH1TimeExtend_apply_on_tail (b T : ℝ≥0) (Φ : C(TimeInterval T, H1))
    (s : Set.Icc (b : ℝ) (T : ℝ)) :
    heightH1TimeExtend T Φ (s : ℝ) = Φ (includeTimeIntervalFrom b T s) :=
  congrArg Φ (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property
    (includeTimeIntervalFrom b T s).property)

/-- The continuous representative of the H¹ right-hand side is the literal
pointwise combination of the three physical L² terms. -/
theorem heightStrongH1RHS_representative_on_tail (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ)
    (r : ℝ) (hr : r ∈ Set.Ioo (b : ℝ) (T : ℝ)) (x : ℝ) :
    let u := heightSlopeTrajectory T Φ
    let U := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u
    let V := mildD2H2Trajectory 0 b T hb hbT (h1D1 φ₀) u
    let s : Set.Icc (b : ℝ) (T : ℝ) := ⟨r, hr.1.le, hr.2.le⟩
    let Q := heightStrongH1RHS b T hb hbT φ₀ Φ s
    h1Representative Q x =
      -(h2Representative0 (U s) x)^2 - h2Representative1 (U s) x - h2Representative1 (V s) x := by
  let u := heightSlopeTrajectory T Φ
  let U := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u
  let V := mildD2H2Trajectory 0 b T hb hbT (h1D1 φ₀) u
  let s : Set.Icc (b : ℝ) (T : ℝ) := ⟨r, hr.1.le, hr.2.le⟩
  let Q := heightStrongH1RHS b T hb hbT φ₀ Φ s
  let P := h2ToL2 (h2Mul (U s) (U s))
  let D₂ := h2D1 (U s)
  let D₄ := h2D1 (V s)
  let R : ℝ → ℂ := fun y =>
    -(h2Representative0 (U s) y)^2 - h2Representative1 (U s) y - h2Representative1 (V s) y
  have hproj : h1ToL2 Q = -P - D₂ - D₄ :=
    (heightStrongH1RHS_physical_projections b T hb hbT φ₀ Φ hWP r hr).1.trans
      (heightStrongRHS_apply b T hb hbT φ₀ Φ s)
  have hQ := h1Representative_ae Q
  rw [hproj] at hQ
  have hae : (h1Representative Q : ℝ → ℂ) =ᵐ[volume] R := by
    filter_upwards [hQ, Lp.coeFn_sub (-P - D₂) D₄, Lp.coeFn_sub (-P) D₂, Lp.coeFn_neg P,
      coeFn_h2ToL2_h2Mul (U s) (U s), h2Representative0_ae (U s),
      h2Representative1_ae (U s), h2Representative1_ae (V s)]
      with y hQy hsub₄ hsub₂ hneg hprod hU₀ hU₁ hV₁
    have h₄ : (-P - D₂ - D₄) y = (-P - D₂) y - D₄ y := hsub₄
    have h₂ : (-P - D₂) y = (-P) y - D₂ y := hsub₂
    have hn : (-P) y = -(P y) := hneg
    calc
      h1Representative Q y = (-P - D₂ - D₄) y := hQy
      _ = -(P y) - D₂ y - D₄ y := by rw [h₄, h₂, hn]
      _ = R y := by
        dsimp only [R]
        rw [hprod, ← hU₀, ← hU₁, ← hV₁, pow_two]
  have hc : Continuous R := (((h2Representative0 (U s)).continuous.pow 2).neg.sub
    (h2Representative1 (U s)).continuous).sub (h2Representative1 (V s)).continuous
  exact congrFun (Measure.eq_of_ae_eq hae (h1Representative Q).continuous hc) x

theorem heightRepresentative_timePDE_on_tail (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ)
    (r : ℝ) (hr : r ∈ Set.Ioo (b : ℝ) (T : ℝ)) (x : ℝ) :
    let a := fun t y : ℝ => h1Representative (heightH1TimeExtend T Φ t) y
    let R := -(iteratedDeriv 1 (a r) x)^2 - iteratedDeriv 2 (a r) x - iteratedDeriv 4 (a r) x
    HasDerivAt (fun t : ℝ => a t x) R r ∧ deriv (fun t : ℝ => a t x) r = R := by
  let s : Set.Icc (b : ℝ) (T : ℝ) := ⟨r, hr.1.le, hr.2.le⟩
  have ha : (fun y => h1Representative (heightH1TimeExtend T Φ r) y) =
      (h1Representative (Φ (includeTimeIntervalFrom b T s)) : ℝ → ℂ) :=
    congrArg (fun A : H1 => (h1Representative A : ℝ → ℂ)) (heightH1TimeExtend_apply_on_tail b T Φ s)
  have hs := (heightRepresentative_spatialDerivatives_on_tail b T hb hbT φ₀ Φ hWP s).2 x
  have h₁ := (congrArg (fun a : ℝ → ℂ => iteratedDeriv 1 a x) ha).trans hs.1
  have h₂ := (congrArg (fun a : ℝ → ℂ => iteratedDeriv 2 a x) ha).trans hs.2.1
  have h₄ := (congrArg (fun a : ℝ → ℂ => iteratedDeriv 4 a x) ha).trans hs.2.2.2
  have hd := (hasDerivAt_heightRepresentative_on_tail b T hb hbT φ₀ Φ hWP r hr).2 x
  rw [h1PointEval_apply, heightStrongH1RHS_representative_on_tail b T hb hbT φ₀ Φ hWP r hr,
    ← h₁, ← h₂, ← h₄] at hd
  exact ⟨hd, hd.deriv⟩

theorem globalHeightRepresentativeTime_restriction_apply (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (T : ℝ≥0) (t : TimeInterval T) :
    globalHeightRepresentativeTime φ₀ hφ (t : ℝ) =
      h1Representative (globalHeightRestriction T (globalHeight φ₀ hφ) t) :=
  globalHeightRepresentativeTime_of_nonneg φ₀ hφ (t : ℝ) t.property.1

theorem globalHeightRepresentativeTime_spatial_and_timePDE (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (r : ℝ) (hr : 0 < r) :
    let F := fun t x : ℝ => globalHeightRepresentativeTime φ₀ hφ t x
    ContDiff ℝ 4 (F r) ∧ ∀ x : ℝ,
      let R := -(iteratedDeriv 1 (F r) x)^2 - iteratedDeriv 2 (F r) x - iteratedDeriv 4 (F r) x
      HasDerivAt (fun t : ℝ => F t x) R r ∧ deriv (fun t : ℝ => F t x) r = R := by
  let b : ℝ≥0 := ⟨r / 2, (half_pos hr).le⟩
  let T : ℝ≥0 := ⟨r + 1, add_nonneg hr.le zero_le_one⟩
  have hb : 0 < b := half_pos hr
  have hrTail : r ∈ Set.Ioo (b : ℝ) (T : ℝ) := ⟨half_lt_self hr, lt_add_of_pos_right r zero_lt_one⟩
  have hbT : b ≤ T := (hrTail.1.trans hrTail.2).le
  let s : Set.Icc (b : ℝ) (T : ℝ) := ⟨r, hrTail.1.le, hrTail.2.le⟩
  let Φ := globalHeightRestriction T (globalHeight φ₀ hφ)
  have hWP := globalHeight_schwartzIntegral φ₀ hφ T
  have hlocal := globalHeightTimeExtend_eventuallyEq φ₀ hφ T r ⟨hr, hrTail.2⟩
  have hspace : (fun x => globalHeightRepresentativeTime φ₀ hφ r x) =
      (h1Representative (Φ (includeTimeIntervalFrom b T s)) : ℝ → ℂ) :=
    congrArg (fun f : ℝ →ᵇ ℂ => (f : ℝ → ℂ))
      (globalHeightRepresentativeTime_restriction_apply φ₀ hφ T (includeTimeIntervalFrom b T s))
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ 4 (fun x => globalHeightRepresentativeTime φ₀ hφ r x)
    rw [hspace]
    exact (heightRepresentative_spatialDerivatives_on_tail b T hb hbT φ₀ Φ hWP s).1
  · intro x
    have hSpatialNow : (fun y => h1Representative (heightH1TimeExtend T Φ r) y) =
        fun y => globalHeightRepresentativeTime φ₀ hφ r y :=
      (congrArg (fun A : H1 => (h1Representative A : ℝ → ℂ))
        (heightH1TimeExtend_apply_on_tail b T Φ s)).trans hspace.symm
    have htime := (heightRepresentative_timePDE_on_tail b T hb hbT φ₀ Φ hWP r hrTail x).1
    dsimp only at htime
    rw [hSpatialNow] at htime
    have hglobal := htime.congr_of_eventuallyEq (hlocal.mono fun t ht =>
      congrArg (fun A : H1 => h1Representative A x) ht)
    exact ⟨hglobal, hglobal.deriv⟩

/-- In a neighborhood of each positive time a fixed tail supplies all spatial derivatives. -/
theorem continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (n : ℕ) (hn : n ≤ 4) :
    ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv n
      (fun x => globalHeightRepresentativeTime φ₀ hφ p.1 x) p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro p hp
  have hr : 0 < p.1 := hp.1
  let b : ℝ≥0 := ⟨p.1 / 2, (half_pos hr).le⟩
  let T : ℝ≥0 := ⟨p.1 + 1, add_nonneg hr.le zero_le_one⟩
  have hb : 0 < b := half_pos hr
  have hrTail : p.1 ∈ Set.Ioo (b : ℝ) (T : ℝ) := ⟨half_lt_self hr, lt_add_of_pos_right p.1 zero_lt_one⟩
  have hbT : b ≤ T := (hrTail.1.trans hrTail.2).le
  let Φ := globalHeightRestriction T (globalHeight φ₀ hφ)
  let u := heightSlopeTrajectory T Φ
  let U := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u
  let V := mildD2H2Trajectory 0 b T hb hbT (h1D1 φ₀) u
  have hWP := globalHeight_schwartzIntegral φ₀ hφ T
  have htail (s : Set.Icc (b : ℝ) (T : ℝ)) :=
    (heightRepresentative_spatialDerivatives_on_tail b T hb hbT φ₀ Φ hWP s).2
  have hNear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∈ Set.Ioo (b : ℝ) (T : ℝ) :=
    continuous_fst.continuousAt.tendsto.eventually (Ioo_mem_nhds hrTail.1 hrTail.2)
  have htransfer (G : C(Set.Icc (b : ℝ) (T : ℝ), H2)) (M : H2 →L[ℂ] (ℝ →ᵇ ℂ))
      (hG : ∀ s : Set.Icc (b : ℝ) (T : ℝ),
        iteratedDeriv n (h1Representative (Φ (includeTimeIntervalFrom b T s)) : ℝ → ℂ) =
          (M (G s) : ℝ → ℂ)) :
      ContinuousWithinAt (fun q : ℝ × ℝ => iteratedDeriv n
        (fun x => globalHeightRepresentativeTime φ₀ hφ q.1 x) q.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) p := by
    let g : ℝ × ℝ → ℂ := fun q => M (G (Set.projIcc (b : ℝ) (T : ℝ) hbT q.1)) q.2
    have hg : Continuous g :=
      (M.continuous.comp (G.continuous.comp (continuous_projIcc.comp continuous_fst))).eval continuous_snd
    have hLoc : (fun q : ℝ × ℝ => iteratedDeriv n
        (fun x => globalHeightRepresentativeTime φ₀ hφ q.1 x) q.2) =ᶠ[𝓝 p] g := by
      filter_upwards [hNear] with q hq
      let s : Set.Icc (b : ℝ) (T : ℝ) := ⟨q.1, hq.1.le, hq.2.le⟩
      have hSpace : (fun x => globalHeightRepresentativeTime φ₀ hφ q.1 x) =
          (h1Representative (Φ (includeTimeIntervalFrom b T s)) : ℝ → ℂ) :=
        congrArg (fun f : ℝ →ᵇ ℂ => (f : ℝ → ℂ))
          (globalHeightRepresentativeTime_restriction_apply φ₀ hφ T (includeTimeIntervalFrom b T s))
      dsimp only [g]
      rw [Set.projIcc_of_mem (a := (b : ℝ)) (b := (T : ℝ)) hbT s.property, hSpace]
      exact congrFun (hG s) q.2
    exact (hg.continuousAt.congr_of_eventuallyEq hLoc).continuousWithinAt
  interval_cases n
  · have hzero : (fun q : ℝ × ℝ => iteratedDeriv 0
          (fun x => globalHeightRepresentativeTime φ₀ hφ q.1 x) q.2) =
        (fun q : ℝ × ℝ => globalHeightRepresentativeTime φ₀ hφ q.1 q.2) :=
      funext fun q => congrFun iteratedDeriv_zero q.2
    rw [hzero]
    exact (continuous_globalHeightRepresentativeTime_joint φ₀ hφ).continuousWithinAt
  · exact htransfer U h2Representative0 (fun s => funext fun x => (htail s x).1)
  · exact htransfer U h2Representative1 (fun s => funext fun x => (htail s x).2.1)
  · exact htransfer V h2Representative0 (fun s => funext fun x => (htail s x).2.2.1)
  · exact htransfer V h2Representative1 (fun s => funext fun x => (htail s x).2.2.2)

theorem globalHeightRepresentativeTime_classical_properties (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    let F := fun t x : ℝ => globalHeightRepresentativeTime φ₀ hφ t x
    (∀ x, ContDiffOn ℝ 1 (fun t : ℝ => F t x) (Set.Ioi 0)) ∧
    (∀ r : ℝ, 0 < r → ContDiff ℝ 4 (F r)) ∧
    Continuous (fun p : ℝ × ℝ => F p.1 p.2) ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun t : ℝ => F t p.2) p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
    (∀ n : ℕ, n ≤ 4 → ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv n (F p.1) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) ∧
    (∀ x, F 0 x = h1Representative φ₀ x) ∧
    (∀ τ : ℝ≥0, F (τ : ℝ) =ᵐ[volume] h1ToL2 (globalHeight φ₀ hφ τ)) ∧
    (∀ r x, star (F r x) = F r x) ∧
    ∀ (r : ℝ), 0 < r → ∀ x : ℝ,
      let R := -(iteratedDeriv 1 (F r) x)^2 - iteratedDeriv 2 (F r) x - iteratedDeriv 4 (F r) x
      HasDerivAt (fun t : ℝ => F t x) R r ∧ deriv (fun t : ℝ => F t x) r = R := by
  exact ⟨contDiffOn_globalHeightRepresentativeTime_at_point φ₀ hφ,
    fun r hr => (globalHeightRepresentativeTime_spatial_and_timePDE φ₀ hφ r hr).1,
    continuous_globalHeightRepresentativeTime_joint φ₀ hφ,
    continuousOn_deriv_globalHeightRepresentativeTime_joint φ₀ hφ,
    continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ₀ hφ,
    fun x => congrArg (fun f : ℝ →ᵇ ℂ => f x) (globalHeightRepresentativeTime_initial φ₀ hφ),
    globalHeightRepresentativeTime_ae φ₀ hφ,
    globalHeightRepresentativeTime_star_fixed φ₀ hφ,
    fun r hr => (globalHeightRepresentativeTime_spatial_and_timePDE φ₀ hφ r hr).2⟩

end KS
