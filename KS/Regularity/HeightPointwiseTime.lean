module

public import KS.Foundations.H1Representatives
public import KS.Regularity.GlobalHeightStrong

/-! # Pointwise time differentiation of the original global height -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BoundedContinuousFunction NNReal Topology

namespace KS

/-- The physical representative of the original global height at real time. -/
def globalHeightRepresentativeTime (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    C(ℝ, ℝ →ᵇ ℂ) :=
  ⟨fun r => h1Representative (globalHeightTimeExtend φ₀ hφ r),
    h1Representative.continuous.comp (globalHeightTimeExtend φ₀ hφ).continuous⟩

theorem globalHeightRepresentativeTime_apply (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀)
    (r : ℝ) :
    globalHeightRepresentativeTime φ₀ hφ r = h1Representative (globalHeightTimeExtend φ₀ hφ r) :=
  rfl

theorem globalHeightRepresentativeTime_of_nonneg (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (r : ℝ) (hr : 0 ≤ r) :
    globalHeightRepresentativeTime φ₀ hφ r = h1Representative (globalHeight φ₀ hφ ⟨r, hr⟩) :=
  congrArg h1Representative (globalHeightTimeExtend_of_nonneg φ₀ hφ r hr)

theorem globalHeightRepresentativeTime_initial (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    globalHeightRepresentativeTime φ₀ hφ 0 = h1Representative φ₀ :=
  congrArg h1Representative (globalHeightTimeExtend_initial φ₀ hφ)

theorem globalHeightRepresentativeTime_ae (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (τ : ℝ≥0) :
    (globalHeightRepresentativeTime φ₀ hφ (τ : ℝ) : ℝ → ℂ) =ᵐ[volume]
      h1ToL2 (globalHeight φ₀ hφ τ) := by
  rw [globalHeightRepresentativeTime_of_nonneg φ₀ hφ (τ : ℝ) τ.property]
  exact h1Representative_ae (globalHeight φ₀ hφ τ)

theorem globalHeightRepresentativeTime_star_fixed (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (r x : ℝ) :
    star (globalHeightRepresentativeTime φ₀ hφ r x) = globalHeightRepresentativeTime φ₀ hφ r x := by
  rw [globalHeightRepresentativeTime_apply, globalHeightTimeExtend_apply]
  exact h1Representative_star_fixed _ (globalHeight_real φ₀ hφ (Real.toNNReal r)) x

theorem hasDerivAt_heightRepresentative_on_tail (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ)
    (r : ℝ) (hr : r ∈ Set.Ioo (b : ℝ) (T : ℝ)) :
    let Q := heightStrongH1RHS b T hb hbT φ₀ Φ ⟨r, hr.1.le, hr.2.le⟩
    HasDerivAt (fun t : ℝ => h1Representative (heightH1TimeExtend T Φ t)) (h1Representative Q) r ∧
      ∀ x : ℝ, HasDerivAt (fun t : ℝ => h1Representative (heightH1TimeExtend T Φ t) x)
        (h1PointEval x Q) r := by
  have h := hasDerivAt_heightH1TimeExtend_on_tail b T hb hbT φ₀ Φ hWP r hr
  exact ⟨(h1Representative.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r h,
    fun x => ((h1PointEval x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r h⟩

/-- Both strong derivatives use the representative of the same positive-time H¹ right-hand side. -/
theorem globalHeightRepresentativeTime_derivative (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (τ : ℝ≥0) (hτ : 0 < τ) :
    let T := τ + 1
    let b := τ / 2
    let hb : 0 < b := half_pos hτ
    let hbτ : b < τ := half_lt_self hτ
    let hτT : τ < T := lt_add_of_pos_right τ zero_lt_one
    let hbT : b ≤ T := (hbτ.trans hτT).le
    let s : Set.Icc (b : ℝ) (T : ℝ) := ⟨(τ : ℝ), hbτ.le, hτT.le⟩
    let Φ := globalHeightRestriction T (globalHeight φ₀ hφ)
    let Q := heightStrongH1RHS b T hb hbT φ₀ Φ s
    HasDerivAt (globalHeightRepresentativeTime φ₀ hφ : ℝ → (ℝ →ᵇ ℂ))
        (h1Representative Q) (τ : ℝ) ∧
      (∀ x : ℝ, HasDerivAt (fun r : ℝ => globalHeightRepresentativeTime φ₀ hφ r x)
        (h1PointEval x Q) (τ : ℝ)) ∧
      deriv (globalHeightRepresentativeTime φ₀ hφ : ℝ → (ℝ →ᵇ ℂ)) (τ : ℝ) = h1Representative Q ∧
      ∀ x : ℝ, deriv (fun r : ℝ => globalHeightRepresentativeTime φ₀ hφ r x) (τ : ℝ) =
        h1PointEval x Q := by
  have hH1 := (globalHeight_strongPDE φ₀ hφ τ hτ).2.1
  have hBCF := (h1Representative.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (τ : ℝ) hH1
  have hPoint (x : ℝ) :=
    ((h1PointEval x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (τ : ℝ) hH1
  exact ⟨hBCF, hPoint, hBCF.deriv, fun x => (hPoint x).deriv⟩

theorem contDiffOn_globalHeightRepresentativeTime (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    ContDiffOn ℝ 1 (globalHeightRepresentativeTime φ₀ hφ : ℝ → (ℝ →ᵇ ℂ)) (Set.Ioi 0) :=
  (h1Representative.restrictScalars ℝ).contDiff.fun_comp_contDiffOn (contDiffOn_globalHeightTimeExtend φ₀ hφ)

theorem contDiffOn_globalHeightRepresentativeTime_at_point (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (x : ℝ) :
    ContDiffOn ℝ 1 (fun r : ℝ => globalHeightRepresentativeTime φ₀ hφ r x) (Set.Ioi 0) :=
  ((BoundedContinuousFunction.evalCLM ℂ x).restrictScalars ℝ).contDiff.fun_comp_contDiffOn
    (contDiffOn_globalHeightRepresentativeTime φ₀ hφ)

theorem continuous_globalHeightRepresentativeTime_joint (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    Continuous (fun p : ℝ × ℝ => globalHeightRepresentativeTime φ₀ hφ p.1 p.2) :=
  ((globalHeightRepresentativeTime φ₀ hφ).continuous.comp continuous_fst).eval continuous_snd

theorem deriv_globalHeightRepresentativeTime_at_point (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (r : ℝ) (hr : 0 < r) (x : ℝ) :
    deriv (fun t : ℝ => globalHeightRepresentativeTime φ₀ hφ t x) r =
      deriv (globalHeightRepresentativeTime φ₀ hφ : ℝ → (ℝ →ᵇ ℂ)) r x := by
  have hDiff := (contDiffOn_globalHeightRepresentativeTime φ₀ hφ).contDiffAt (Ioi_mem_nhds hr)
  have h := (hDiff.differentiableAt (by simp)).hasDerivAt
  exact (((BoundedContinuousFunction.evalCLM ℂ x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r h).deriv

theorem continuousOn_deriv_globalHeightRepresentativeTime_joint (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun r : ℝ => globalHeightRepresentativeTime φ₀ hφ r p.2) p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hBCF := (contDiffOn_globalHeightRepresentativeTime φ₀ hφ).continuousOn_deriv_of_isOpen
    isOpen_Ioi le_rfl
  have htime : ContinuousOn
      (fun p : ℝ × ℝ => deriv (globalHeightRepresentativeTime φ₀ hφ : ℝ → (ℝ →ᵇ ℂ)) p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    hBCF.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  refine (htime.eval continuous_snd.continuousOn).congr ?_
  intro p hp
  exact deriv_globalHeightRepresentativeTime_at_point φ₀ hφ p.1 hp.1 p.2

end KS
