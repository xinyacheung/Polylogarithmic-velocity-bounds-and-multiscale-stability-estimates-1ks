import KS.Stability.PhysicalSpace.ActualMovingRegularizedPrimitive
import KS.Stability.Estimates.MovingObservationTimeTrace

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- Two actual endpoint traces on a compact positive elapsed window,
with the moving test's speed term present in the weak right-hand side. -/
theorem IsPhysicalLinearizedHeight.actual_moving_weighted_time_trace
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (hs : 0 < s) (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ y, (ρ y).im = 0)
    (p s₀ x χ : ℝ) {a b : ℝ} (hab : a ≤ b) (ha : (s : ℝ) < a)
    (hb : b < (s : ℝ)+(T : ℝ)) (B : ℝ → ℝ) {K : NNReal}
    (hB : LipschitzOnWith K B (Icc a b)) :
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    let y := fun τ => x+p*(τ-s₀)
    let Y := fun τ => Real.exp (-B τ)*χ*V τ (y τ)
    let D := fun τ => χ*((linearizedHeightWeakRHS φ hφ s T P (centeredLinearizedHeightKernel ρ (y τ))
      (τ-s)).re+p*deriv (V τ) (y τ))
    let J := fun τ => Real.exp (-B τ)*Y τ*D τ-deriv B τ*(Y τ)^2
    let τₐ : TimeInterval T := ⟨a-(s : ℝ),by linarith,by linarith⟩
    let τᵦ : TimeInterval T := ⟨b-(s : ℝ),by linarith,by linarith⟩
    IntervalIntegrable J volume a b ∧
      (∫ τ in a..b,J τ) =
        (Real.exp (-B b)*χ*(schwartzTestL2 (centeredLinearizedHeightKernel ρ (y b)) (h1ToL2 (P τᵦ))).re)^2/2-
        (Real.exp (-B a)*χ*(schwartzTestL2 (centeredLinearizedHeightKernel ρ (y a)) (h1ToL2 (P τₐ))).re)^2/2 := by
  dsimp only
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
  let y := fun τ => x+p*(τ-s₀)
  let v := fun τ => χ*V τ (y τ)
  let D := fun τ => χ*((linearizedHeightWeakRHS φ hφ s T P (centeredLinearizedHeightKernel ρ (y τ))
    (τ-s)).re+p*deriv (V τ) (y τ))
  have hD (τ : ℝ) (hτ : τ ∈ Icc a b) : HasDerivAt v (D τ) τ :=
    (hP.hasDerivAt_moving_regularized_value φ hφ s T P₀ P ρ hcρ p s₀ x τ
      ⟨ha.trans_le hτ.1,hτ.2.trans_lt hb⟩).const_mul χ
  let δ : NNReal := ⟨a-(s : ℝ), by linarith⟩
  have hδ : 0 < δ := by exact sub_pos.mpr ha
  have hδT : δ ≤ T := by change a-(s : ℝ) ≤ (T : ℝ); linarith
  let R := |x|+|p| * (|a|+|b|+|s₀|)+1
  have hR₀ : 0 ≤ R := by dsimp [R]; positivity
  have hR : -R ≤ R := by linarith only [hR₀]
  have hCτ (τ : ℝ) (hτ : τ ∈ Icc a b) : (τ,y τ) ∈ Icc ((s : ℝ)+(δ : ℝ)) ((s : ℝ)+T) ×ˢ Icc (-R) R := by
    refine ⟨⟨?_,hτ.2.trans hb.le⟩,?_⟩
    · change (s : ℝ)+(a-(s : ℝ)) ≤ τ
      linarith only [hτ.1]
    have hτB : |τ| ≤ |a|+|b| := by
      apply abs_le.mpr
      constructor
      · linarith only [hτ.1,neg_abs_le a,abs_nonneg b]
      · linarith only [hτ.2,le_abs_self b,abs_nonneg a]
    apply abs_le.mp
    dsimp only [y,R]
    calc
      _ ≤ |x|+|p| * |τ-s₀| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |x|+|p| * (|a|+|b|+|s₀|) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hτB le_rfl)) (abs_nonneg _))
      _ ≤ _ := by linarith
  have hy : Continuous (fun τ => (τ,y τ)) :=
    continuous_id.prodMk (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  have hWeak := (hP.regularized_kernel_joint_continuity φ hφ s T δ hs hδ hδT P₀ P ρ hcρ hρ hR).2
  have hWeak' := hWeak.comp hy.continuousOn hCτ
  let cl := fun τ => projIcc 0 (T : ℝ) T.property (τ-(s : ℝ))
  have hCl (τ : ℝ) (hτ : τ ∈ Icc a b) : (s : ℝ)+(cl τ : ℝ)=τ := by
    have H : τ-(s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨by linarith only [hτ.1,ha],by linarith only [hτ.2,hb]⟩
    have E := congrArg Subtype.val (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property H)
    change (cl τ : ℝ) = τ-(s : ℝ) at E
    linarith only [E]
  have hSp := hP.regularized_jet_joint_continuous φ hφ s T P₀ P ρ hcρ 1
  change Continuous (fun z : ℝ × ℝ => iteratedDeriv 1 (V ((s : ℝ)+(cl z.1 : ℝ))) z.2) at hSp
  simp only [iteratedDeriv_one] at hSp
  have hSp' : ContinuousOn (fun τ => deriv (V τ) (y τ)) (Icc a b) := by
    apply (hSp.comp hy).continuousOn.congr
    intro τ hτ
    change deriv (V τ) (y τ) = deriv (V ((s : ℝ)+(cl τ : ℝ))) (y τ)
    rw [hCl τ hτ]
  have hDC : ContinuousOn D (Icc a b) :=
    continuousOn_const.mul (hWeak'.add (continuousOn_const.mul hSp'))
  obtain ⟨K',hK'⟩ := isCompact_Icc.bddAbove_image hDC.norm
  let K'' : NNReal := ⟨max 0 K',le_max_left _ _⟩
  have hVL : LipschitzOnWith K'' v (Icc a b) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun τ hτ => (hD τ hτ).hasDerivWithinAt)
    intro τ hτ
    exact_mod_cast (hK' (mem_image_of_mem _ hτ)).trans (le_max_right 0 K')
  have hV : AbsolutelyContinuousOnInterval v a b := by
    rw [← uIcc_of_le hab] at hVL
    exact hVL.absolutelyContinuousOnInterval
  obtain ⟨hI,hE⟩ := weighted_sq_time_trace_of_local_derivatives hab B v D hB hV
    (fun τ hτ => hD τ ⟨hτ.1.le,hτ.2.le⟩)
  let Y := fun τ => Real.exp (-B τ)*χ*V τ (y τ)
  have hY (τ : ℝ) : Real.exp (-B τ)*v τ = Y τ := by dsimp only [v,Y]; ring
  simp_rw [hY] at hI hE
  refine ⟨hI,?_⟩
  let τₐ : TimeInterval T := ⟨a-(s : ℝ),by linarith,by linarith⟩
  let τᵦ : TimeInterval T := ⟨b-(s : ℝ),by linarith,by linarith⟩
  have ha' : (s : ℝ)+(τₐ : ℝ)=a := by dsimp [τₐ]; ring
  have hb' : (s : ℝ)+(τᵦ : ℝ)=b := by dsimp [τᵦ]; ring
  have hVa := hP.regularizedValue_at φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) τₐ (y a)
  have hVb := hP.regularizedValue_at φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) τᵦ (y b)
  rw [ha'] at hVa
  rw [hb'] at hVb
  simpa only [Y,V,hVa,hVb] using hE


end KS.Stability
