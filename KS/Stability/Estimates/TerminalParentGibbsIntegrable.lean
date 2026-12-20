import KS.Stability.Estimates.TerminalParentContactFromBalances
import KS.Stability.Localization.GibbsPolynomialMoments
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal Topology ContDiff
namespace KS.Stability

/-- Only the two signed weak balances must come from the physical
distributional limit. The current integrability follows on the same
product measure from the height continuity and the fourth moment. -/
theorem actual_terminal_gibbs_balances_of_currents_of_le (a b l h : ℝ)
    (ab : a≤b) (lh : l≤h) (F w : ℝ × ℝ → ℝ)
    (height : ContinuousOn F (Icc a b ×ˢ Icc l h))
    (moment : MemLp w 4 ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))))
    (currents :
      let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
      ∀ (p : ℝ) (ψ χ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
        ContDiff ℝ (⊤ : ℕ∞) χ → tsupport χ ⊆ Ioo a b ×ˢ Ioo l h →
        (∀ z,0≤χ z) → ∀ τ > 0,
        let W := fun z => χ z*Real.exp ((ψ z-F z)/τ)
        let v := fun z => w z-p
        let B := fun z => fderiv ℝ ψ z (1,p)-p^2/2
        let q := fun z => fderiv ℝ ψ z (0,1)-p
        let d := fun z => fderiv ℝ χ z (1,p)
        let e := fun z => (v z)^2/2*d z+(v z)^3/3*fderiv ℝ χ z (0,1)
        let H := fun z => W z*(B z+(v z)^2/2)
        let E := fun z => W z*(((v z)^2/2)*(B z+(v z)^2/2)+((v z)^3/3)*(q z-v z))
        let D := fun z => Real.exp ((ψ z-F z)/τ)*d z
        let J := fun z => Real.exp ((ψ z-F z)/τ)*e z
        (∫ z,H z ∂μ)+τ*(∫ z,D z ∂μ)=0 ∧ 0≤(∫ z,E z ∂μ)+τ*(∫ z,J z ∂μ)) :
    TerminalGibbsBalances a b l h F (fun t x => w (t,x)) := by
  intro p ψ χ ps cs support χp τ tp gap W v B q d e H E D J
  let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
  let box := Icc a b ×ˢ Icc l h
  have bx : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have ss : Ioc a b ×ˢ Ioc l h⊆box := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have ae : ∀ᵐ z ∂μ,z∈box := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono ss
  have ib (f : ℝ × ℝ → ℝ) (c : ContinuousOn f box) : Integrable f μ := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact (c.integrableOn_compact bx).mono_set ss
  have mul {f g : ℝ × ℝ → ℝ} (cf : ContinuousOn f box) (ig : Integrable g μ) :
      Integrable (fun z => f z*g z) μ := by
    obtain ⟨K,bnd⟩ := bx.exists_bound_of_continuousOn cf
    exact ig.bdd_mul (ib f cf).aestronglyMeasurable (ae.mono bnd)
  have vm : MemLp v 4 μ := moment.sub (memLp_const p)
  have P : Integrable (fun z => (v z)^2) μ := by
    have L : MemLp v 2 μ := vm.mono_exponent (by norm_num)
    simpa only [Real.norm_eq_abs,sq_abs] using L.integrable_norm_pow' (p:=2)
  have expc : ContinuousOn (fun z => Real.exp (gap z/τ)) box :=
    Real.continuous_exp.comp_continuousOn ((ps.continuous.continuousOn.sub height).div_const τ)
  have Wc : ContinuousOn W box := cs.continuous.continuousOn.mul expc
  have Bc : Continuous B := ((ps.continuous_fderiv (by simp)).clm_apply continuous_const).sub continuous_const
  have qc : Continuous q := ((ps.continuous_fderiv (by simp)).clm_apply continuous_const).sub continuous_const
  have dc : Continuous d := (cs.continuous_fderiv (by simp)).clm_apply continuous_const
  have sc : Continuous (fun z => fderiv ℝ χ z (0,1)) :=
    (cs.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨bulk,entropy,ring₁,ring₂⟩ := local_gibbs_polynomial_moments a b l h ab lh
    v χ B q d (fun z => fderiv ℝ χ z (0,1)) vm cs.continuous.continuousOn
    Bc.continuousOn qc.continuousOn dc.continuousOn sc.continuousOn
  refine ⟨ib W Wc,mul Wc P,?_,?_,mul expc ring₁,mul expc ring₂,?_⟩
  · convert mul expc bulk using 1
    ext z
    dsimp only [H,W]
    ring
  · convert mul expc entropy using 1
    ext z
    dsimp only [E,W]
    ring
  · exact currents p ψ χ ps cs support χp τ tp

theorem actual_terminal_gibbs_balances_of_currents (a b l h : ℝ)
    (F w : ℝ × ℝ → ℝ)
    (height : ContinuousOn F (Icc a b ×ˢ Icc l h))
    (moment : MemLp w 4 ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))))
    (currents :
      let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
      ∀ (p : ℝ) (ψ χ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
        ContDiff ℝ (⊤ : ℕ∞) χ → tsupport χ ⊆ Ioo a b ×ˢ Ioo l h →
        (∀ z,0≤χ z) → ∀ τ > 0,
        let W := fun z => χ z*Real.exp ((ψ z-F z)/τ)
        let v := fun z => w z-p
        let B := fun z => fderiv ℝ ψ z (1,p)-p^2/2
        let q := fun z => fderiv ℝ ψ z (0,1)-p
        let d := fun z => fderiv ℝ χ z (1,p)
        let e := fun z => (v z)^2/2*d z+(v z)^3/3*fderiv ℝ χ z (0,1)
        let H := fun z => W z*(B z+(v z)^2/2)
        let E := fun z => W z*(((v z)^2/2)*(B z+(v z)^2/2)+((v z)^3/3)*(q z-v z))
        let D := fun z => Real.exp ((ψ z-F z)/τ)*d z
        let J := fun z => Real.exp ((ψ z-F z)/τ)*e z
        (∫ z,H z ∂μ)+τ*(∫ z,D z ∂μ)=0 ∧ 0≤(∫ z,E z ∂μ)+τ*(∫ z,J z ∂μ)) :
    TerminalGibbsBalances a b l h F (fun t x => w (t,x)) := by
  by_cases ab : a≤b
  · by_cases lh : l≤h
    · exact actual_terminal_gibbs_balances_of_currents_of_le a b l h ab lh F w height moment currents
    · intro p ψ χ ps cs support χp τ tp gap W v B q d e H E D J
      simp [Ioc_eq_empty_of_le (le_of_not_ge lh)]
  · intro p ψ χ ps cs support χp τ tp gap W v B q d e H E D J
    simp [Ioc_eq_empty_of_le (le_of_not_ge ab)]

end KS.Stability
