import KS.Stability.PhysicalSpace.LinearizedHeightCutoffErrorWindow
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffEstimate
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- For every fixed regularizing kernel and time window the *unpaired*
whole-line physical cutoff force decays in space-time L². It can therefore
be tested against clamped adjoints varying with the cutoff radius. -/
theorem IsPhysicalLinearizedHeight.root_cutoff_source_square
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (s T : ℝ≥0) (hs : 0<s)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ x,(ρ x).im=0)
    (a₀ c₀ : TimeInterval T) (hac₀ : (a₀:ℝ)≤c₀) :
    let a := (s:ℝ)+(a₀:ℝ)
    let c := (s:ℝ)+(c₀:ℝ)
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
    let u := fun t : ℝ => projIcc 0 (T:ℝ) T.property (t-s)
    let τ := fun t => (s:ℝ)+(u t:ℝ)
    let tc := fun t => (projIcc a c (add_le_add (le_refl (s:ℝ)) hac₀) t:ℝ)
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    ∃ B : ℝ,0≤B ∧ ∀ R : ℝ,1≤R →
      let E := fun p : ℝ×ℝ => linearizedHeightCutoffSource (physicalLinearizedHeightCutoff R)
        (V (τ p.1)) (physicalKSHeightSlope φ hφ (tc p.1)) p.2
      MemLp E 2 μ ∧ ∫ p,(E p)^2 ∂μ≤B/R^2 := by
  intro a c μ u τ tc V
  have ha : 0<a := add_pos_of_pos_of_nonneg hs a₀.property.1
  have hac : a≤c := add_le_add (le_refl (s:ℝ)) hac₀
  let J := fun n (p : ℝ×ℝ) => iteratedDeriv n (V (τ p.1)) p.2
  have jc (n : ℕ) : Continuous (J n) := hP.regularized_jet_joint_continuous φ hφ s T P₀ P ρ hcρ n
  have jm (n : ℕ) : MemLp (J n) 2 μ := (memLp_two_iff_integrable_sq (jc n).aestronglyMeasurable).mpr
    (hP.regularized_jet_window_sq_integrable φ hφ s T P₀ P ρ hcρ hρ n a c)
  let cl := fun p : ℝ×ℝ => (tc p.1,p.2)
  have hc : Continuous cl := (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have inside (p : ℝ×ℝ) : cl p∈Ioi (0:ℝ) ×ˢ univ := ⟨ha.trans_le (projIcc a c hac p.1).property.1,mem_univ _⟩
  have uc : Continuous (Function.uncurry (physicalKSHeightSlope φ hφ) ∘ cl) := by
    have H : ContinuousOn (Function.uncurry (physicalKSHeightSlope φ hφ)) (Ioi (0:ℝ) ×ˢ univ) :=
      continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ 1 (by norm_num)))
    exact H.comp_continuous hc inside
  obtain ⟨L,hL,hU⟩ := physicalKSHeightSlope_uniform_bound φ hφ ha hac
  obtain ⟨B,hB,cut⟩ := physicalLinearizedHeightCutoff_derivative_cap
  let D := fun p => 4*|J 3 p|+6*|J 2 p|+6*|J 1 p|+(2+L)*|J 0 p|
  have dm : MemLp D 2 μ := by
    simpa only [D,Real.norm_eq_abs,Pi.add_def] using (((((jm 3).norm.const_mul 4).add ((jm 2).norm.const_mul 6)).add ((jm 1).norm.const_mul 6)).add ((jm 0).norm.const_mul (2+L)))
  have dint := (memLp_two_iff_integrable_sq dm.aestronglyMeasurable).mp dm
  refine ⟨B^2*(∫ p,(D p)^2 ∂μ),mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _)),?_⟩
  intro R hR E
  let χ := physicalLinearizedHeightCutoff R
  have capPos : 0≤B/R := div_nonneg hB (zero_le_one.trans hR)
  have ec : Continuous E := by
    have cc (n : ℕ) (hn : n≤4) : Continuous (fun p : ℝ×ℝ => iteratedDeriv n χ p.2) :=
      (ContDiff.continuous_iteratedDeriv n (physicalLinearizedHeightCutoff_smooth R) (by exact_mod_cast hn)).comp continuous_snd
    have c1 := cc 1 (by decide)
    have j1 := jc 1
    have j0 := jc 0
    simp only [iteratedDeriv_one,iteratedDeriv_zero,J] at c1 j1 j0
    exact ((((continuous_const.mul c1).mul (jc 3)).add ((continuous_const.mul (cc 2 (by decide))).mul (jc 2))).add
      (((continuous_const.mul (cc 3 (by decide))).add (continuous_const.mul c1)).mul j1)).add
        ((((cc 4 le_rfl).add (cc 2 (by decide))).add (uc.mul c1)).mul j0)
  have bound (p : ℝ×ℝ) : |E p|≤(B/R)*D p := by
    have h := linearizedHeightCutoffSource_abs_le χ (V (τ p.1)) (physicalKSHeightSlope φ hφ (tc p.1)) p.2 capPos hL
      (by simpa only [iteratedDeriv_one] using cut R p.2 1 hR le_rfl (by decide))
      (cut R p.2 2 hR (by decide) (by decide)) (cut R p.2 3 hR (by decide) (by decide)) (cut R p.2 4 hR (by decide) le_rfl)
      (hU (tc p.1) (projIcc a c hac p.1).property p.2)
    simpa only [D,J,iteratedDeriv_one,iteratedDeriv_zero] using h
  have sqb (p : ℝ×ℝ) := pow_le_pow_left₀ (abs_nonneg _) (bound p) 2
  simp only [sq_abs,mul_pow] at sqb
  have di := dint.const_mul ((B/R)^2)
  have ei : Integrable (fun p => (E p)^2) μ := di.mono' (ec.pow 2).aestronglyMeasurable
    (Eventually.of_forall (fun p => by change ‖(E p)^2‖≤(B/R)^2*(D p)^2; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (E p))];exact sqb p))
  refine ⟨(memLp_two_iff_integrable_sq ec.aestronglyMeasurable).mpr ei,(integral_mono ei di sqb).trans_eq ?_⟩
  rw [integral_const_mul,div_pow]
  ring
end KS.Stability