import KS.Stability.Estimates.NormalizedCutoffJetProduct
import KS.Stability.Estimates.FixedCompactFourierData
import KS.Stability.PhysicalSpace.ActualNormalizedCutoffSources
import KS.Stability.Localization.QuarticBoundedConvolution

open MeasureTheory Set Filter
open scoped FourierTransform ContDiff BigOperators Topology

namespace KS.Stability

/-- On the protected cylinder the nonlinear source with n additional
derivatives costs only C B² times the integrable second-order kernel,
where B controls the already constructed local jets through n. -/
theorem localQuartic_nonlinear_cutoff_flux_rate (n : ℕ) (hn : n ≤ 3)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    (hzero : ∀ x ∉ Icc (-2 : ℝ) 2, χ x = 0)
    (hχ₀ : ∀ x, |χ x| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ (v : ℝ → ℝ), ContDiff ℝ 4 v → (∀ y ∈ Icc (-2 : ℝ) 2, |v y| ≤ 1) →
      ∀ B ≥ (0 : ℝ), (∀ y ∈ Icc (-2 : ℝ) 2, ∀ j ≤ n, |iteratedDeriv j v y| ≤ B) →
      ∀ x : ℝ,
      ‖∫ y, 𝓕⁻ (localQuarticMultiplier (2+n) ε τ) (x-y)*((χ y*(v y)^2 : ℝ) : ℂ)‖ ≤
        C*B^2*τ^(-1/2 : ℝ) := by
  let I := Icc (-2 : ℝ) 2
  have HC (j : Fin (n+1)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ I, |iteratedDeriv (j : ℕ) χ y| ≤ K := by
    have hc := (hχ.continuous_iteratedDeriv j.val (by exact_mod_cast (show j.val ≤ 4 from by omega))).abs
    obtain ⟨K,hK⟩ := (isCompact_Icc.image hc).bddAbove
    exact ⟨max 0 K,le_max_left _ _,fun y hy => (hK (mem_image_of_mem _ hy)).trans (le_max_right _ _)⟩
  choose D hD₀ hD using HC
  let K := ∑ j : Fin (n+1), D j
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => hD₀ j
  have hχB (y : ℝ) (hy : y ∈ I) (j : ℕ) (hj : j ≤ n) : |iteratedDeriv j χ y| ≤ K := by
    let i : Fin (n+1) := ⟨j,by omega⟩
    exact (hD i y hy).trans (Finset.single_le_sum (fun k _ => hD₀ k) (Finset.mem_univ i))
  let L := ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let M := ∑ m : Fin (n+1), ∑ j ∈ Finset.range (m.val+1), (m.val.choose j : ℝ)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hML (m : ℕ) (hm : m ≤ n) : (∑ j ∈ Finset.range (m+1), (m.choose j : ℝ)) ≤ M := by
    let i : Fin (n+1) := ⟨m,by omega⟩
    have hmp (k : Fin (n+1)) : 0 ≤ ∑ j ∈ Finset.range (k.val+1), (k.val.choose j : ℝ) :=
      Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
    exact Finset.single_le_sum (fun k _ => hmp k) (Finset.mem_univ i)
  obtain ⟨C,hC,H⟩ := localQuartic_bounded_convolution 2
  refine ⟨C*(L*K*M),by positivity,?_⟩
  intro ε hε τ hτ v hv hA B hB hVB x
  let w := fun y => ((χ y*(v y)^2 : ℝ) : ℂ)
  have hVR : ContDiff ℝ n v := hv.of_le (by exact_mod_cast (show n ≤ 4 by omega))
  have hχR : ContDiff ℝ n χ := hχ.of_le (by exact_mod_cast (show n ≤ 4 by omega))
  have hwR : ContDiff ℝ n (χ*(v*v)) := hχR.mul (hVR.mul hVR)
  have hw : ContDiff ℝ n w := by
    have e : w = fun y => ((χ*(v*v)) y : ℂ) := by funext y; simp only [w,Pi.mul_apply,pow_two]
    rw [e]
    exact Complex.ofRealCLM.contDiff.comp hwR
  have hZ (y : ℝ) (hy : y ∉ I) : w y = 0 := by simp [w,hzero y hy]
  have hWI (m : ℕ) (hm : m ≤ n) : Integrable (iteratedDeriv m w) :=
    integrable_iteratedDeriv_of_fixed_compact_cutoff hw hZ hm
  have hBW (y : ℝ) : ‖w y‖ ≤ 1 := by
    by_cases hy : y ∈ I
    · change ‖((χ y*(v y)^2 : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow]
      have h := (pow_le_pow_left₀ (abs_nonneg (v y)) (hA y hy) 2)
      exact (mul_le_mul (hχ₀ y) (by simpa only [one_pow] using h) (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · rw [hZ y hy,norm_zero]
      exact zero_le_one
  let T := L*K*M*B^2
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hBWn (y : ℝ) : ‖iteratedDeriv n w y‖ ≤ T := by
    by_cases hy : y ∈ I
    · have hV₂ (m : ℕ) (hm : m ≤ n) : |iteratedDeriv m (v*v) y| ≤ M*B^2 := by
        have hV : ContDiffAt ℝ m v y := (hVR.of_le (by exact_mod_cast hm)).contDiffAt
        have h := iteratedDeriv_mul_of_local_jet_bound m hV hV hB hB
          (fun k hk => hVB y hy k (hk.trans hm)) (fun k hk => hVB y hy k (hk.trans hm))
        exact h.trans (by rw [mul_assoc,←pow_two]; exact mul_le_mul_of_nonneg_right (hML m hm) (sq_nonneg _))
      have h := iteratedDeriv_mul_of_local_jet_bound n hχR.contDiffAt (hVR.mul hVR).contDiffAt
        hK (mul_nonneg hM (sq_nonneg B)) (hχB y hy) hV₂
      rw [show w = (fun z => (((χ*(v*v)) z : ℝ) : ℂ)) from by funext z; simp only [w,Pi.mul_apply,pow_two],
        congrFun (iteratedDeriv_comp_coeReal _ n hwR) y,Complex.norm_real,Real.norm_eq_abs]
      exact h.trans_eq (by dsimp [T,L]; ring)
    · have hNear : ∀ᶠ z in 𝓝 y, z ∈ Iᶜ := isClosed_Icc.isOpen_compl.mem_nhds hy
      have hE : w =ᶠ[𝓝 y] fun _ : ℝ => (0 : ℂ) := hNear.mono hZ
      rw [hE.iteratedDeriv_eq,iteratedDeriv_fun_const_zero,norm_zero]
      exact hT
  rw [localQuartic_move_derivatives_to_cutoff_flux hε hτ n w hw hWI
    1 T zero_le_one hT hBW hBWn x]
  have h := (H ε hε τ hτ (iteratedDeriv n w) T hT
    (hw.continuous_iteratedDeriv n le_rfl).aestronglyMeasurable (Eventually.of_forall hBWn) x).2
  change _ ≤ C*T*τ^(-(2 : ℝ)/4) at h
  rw [show (-(2 : ℝ)/4) = (-1/2 : ℝ) by norm_num] at h
  exact h.trans_eq (by dsimp [T]; ring)


end KS.Stability
