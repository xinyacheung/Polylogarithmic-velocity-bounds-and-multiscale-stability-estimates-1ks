import KS.Stability.Clamped.DaviesCutoffError

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology
namespace KS.Stability

theorem davies_cutoff_error_tendsto (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (hr : ∀ x, (ρ x).im = 0)
    (u v : TimeInterval T) (huv : (u : ℝ) ≤ v) (w : ℝ → ℝ) (hw : Measurable w) (hb : ∀ x, |w x| ≤ 1) :
    let a := (s : ℝ)+(u : ℝ)
    let c := (s : ℝ)+(v : ℝ)
    let V := linearizedHeightRegularizedValue φ hφ s T p P (centeredLinearizedHeightKernel ρ)
    let U := physicalKSHeightSlope φ hφ
    let S := fun (n : ℕ) t => let R := (n : ℝ)+1; let χ := physicalLinearizedHeightCutoff R
      ∫ x in -(3*R)..3*R, w x*(χ x*V t x*linearizedHeightCutoffSource χ (V t) (U t) x)
    (∀ n, IntervalIntegrable (S n) volume a c) ∧ Tendsto (fun n => ∫ t in a..c, S n t) atTop (𝓝 0) := by
  intro a c V U S
  let μ := (volume.restrict (Ioc a c)).prod (volume : Measure ℝ)
  have hac : a ≤ c := add_le_add_right huv _
  let τ (t : ℝ) := (s : ℝ)+(Set.projIcc 0 (T : ℝ) T.property (t-s) : ℝ)
  let tcoord (t : ℝ) := (Set.projIcc a c hac t : ℝ)
  let χ (n : ℕ) := physicalLinearizedHeightCutoff ((n : ℝ)+1)
  let F (n : ℕ) (q : ℝ × ℝ) := w q.2*((χ n q.2)*V (τ q.1) q.2*
    linearizedHeightCutoffSource (χ n) (V (τ q.1)) (U (tcoord q.1)) q.2)
  obtain ⟨B,hB,H⟩ := davies_cutoff_error φ hφ s T hs p P hP ρ hc hr u v huv
  have H' (n : ℕ) : Integrable (F n) μ ∧ ∫ q, |F n q| ∂μ ≤ B/((n : ℝ)+1) :=
    H _ (le_add_of_nonneg_left (Nat.cast_nonneg n)) w hw hb
  have he (n : ℕ) (t : ℝ) (ht : t ∈ Ioc a c) : S n t = ∫ x, F n (t,x) := by
    let R := (n : ℝ)+1
    have hR : 0 < R := by dsimp [R]; positivity
    have htI : t ∈ Icc a c := ⟨ht.1.le,ht.2⟩
    have hx : t-s ∈ Icc 0 (T : ℝ) := by
      change (s : ℝ)+u < t ∧ t ≤ (s : ℝ)+v at ht
      exact ⟨by linarith only [ht.1,u.property.1],by linarith only [ht.2,v.property.2]⟩
    have hτ : τ t = t := by
      have Hx := congrArg Subtype.val (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property hx)
      dsimp only [τ]; rw [Hx]; exact add_sub_cancel _ _
    have ht' : tcoord t = t := congrArg Subtype.val (Set.projIcc_of_mem hac htI)
    have hh (x : ℝ) : F n (t,x) = w x*(χ n x*V t x*linearizedHeightCutoffSource (χ n) (V t) (U t) x) := by
      dsimp only [F]; rw [hτ,ht']
    change (∫ x in -(3*R)..3*R, w x*(χ n x*V t x*linearizedHeightCutoffSource (χ n) (V t) (U t) x)) = _
    rw [← funext hh,intervalIntegral.integral_of_le (by linarith : -(3*R) ≤ 3*R)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hxo
    have hd : 2*R < |x| := by
      by_contra! h
      exact hxo ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
    have hz : χ n x = 0 := by simpa [χ,R] using (physicalLinearizedHeightCutoff_geometry hR x).2.2.2 hd 0
    simp [hh,hz]
  have hi (n : ℕ) : IntervalIntegrable (S n) volume a c :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mpr ((H' n).1.integral_prod_left.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => (he n t ht).symm))
  refine ⟨hi,?_⟩
  have hN : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have Hlim : Tendsto (fun n : ℕ => B/((n : ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hN).const_mul B
  apply squeeze_zero_norm (fun n => ?_) Hlim
  have heq : (∫ t in a..c, S n t) = ∫ q, F n q ∂μ := by
    rw [integral_prod _ (H' n).1,intervalIntegral.integral_of_le hac]
    exact setIntegral_congr_fun measurableSet_Ioc (he n)
  rw [heq]
  exact (norm_integral_le_integral_norm _).trans (H' n).2

end KS.Stability