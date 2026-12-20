import KS.Stability.Localization.GibbsPairLimit
import KS.Stability.Localization.GibbsPolynomialMoments
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace KS.Stability
/-- Fixed physical receiver and test: the genuine approximate balances
give the desired two limiting physical-volume identities, including the ring. -/
theorem local_physical_gibbs_pair_assembly (a b l h : ℝ) (ab : a≤b) (lh : l≤h) (p τ : ℝ)
    (F χ ψ : ℝ×ℝ→ℝ) (cχ : ContDiff ℝ (⊤ : ℕ∞) χ) (cψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (W t x : ℕ→ℝ×ℝ→ℝ) (K : ℝ) (kp : 0≤K) :
    let R := Icc a b ×ˢ Icc l h
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    let E := fun z => Real.exp ((ψ z-F z)/τ)
    ContinuousOn F R → (∀ n,ContinuousOn (W n) R) → (∀ n,∀ z∈R,|W n z|≤K) →
    (∀ z∈R,Tendsto (fun n => W n z) atTop (𝓝 (E z))) →
    ∀ w : Lp ℝ 4 μ,
    let v := fun z : ℝ×ℝ => w z-p
    let η := fun z => (v z)^2/2
    let f := fun z => (v z)^3/3
    let B := fun z => fderiv ℝ ψ z (1,p)-p^2/2
    let q := fun z => fderiv ℝ ψ z (0,1)-p
    let D := fun z => fderiv ℝ χ z (1,p)
    let J := fun z => η z*D z+f z*fderiv ℝ χ z (0,1)
    let H := fun z => χ z*(B z+η z)
    let Q := fun z => χ z*(η z*(B z+η z)+f z*(q z-v z))
    (∀ n,AEStronglyMeasurable (t n) μ ∧ AEStronglyMeasurable (x n) μ) →
    (∀ n,Integrable (fun z => (t n z)^2) μ) → (∀ n,Integrable (fun z => (x n z)^4) μ) →
    Tendsto (fun n => ∫ z,(t n z)^2 ∂μ) atTop (𝓝 0) → Tendsto (fun n => ∫ z,(x n z)^4 ∂μ) atTop (𝓝 0) →
    (∀ n,(∫ z,W n z*(H z+τ*D z-χ z*(t n z+p*x n z)) ∂μ)=0 ∧
        0≤∫ z,W n z*(Q z+τ*J z-χ z*(η z*t n z+(p*η z+f z)*x n z)) ∂μ) →
    (∫ z,E z*H z ∂μ)+τ*(∫ z,E z*D z ∂μ)=0 ∧ 0≤(∫ z,E z*Q z ∂μ)+τ*(∫ z,E z*J z ∂μ) := by
  intro R μ E fc cw cap limit w v η f B q D J H Q em it ix tc xc bal
  have sm {g : ℝ×ℝ→ℝ} (cg : ContinuousOn g R) : AEStronglyMeasurable g μ := by
    dsimp only [μ]; rw [Measure.prod_restrict]
    apply ((cg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable
  have ae : ∀ᵐ z ∂μ,z∈R := by
    dsimp only [μ]; rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have econt : ContinuousOn E R := Real.continuous_exp.comp_continuousOn ((cψ.continuous.continuousOn.sub fc).div_const τ)
  obtain ⟨L,CL⟩ := (show IsCompact R from isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cχ.continuous.continuousOn
  let k := max K L
  have ck : 0≤k := kp.trans (le_max_left ..)
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  let : IsFiniteMeasure (volume.restrict (Ioc l h)) := ⟨by simp⟩
  let : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have vm : MemLp v 4 μ := (Lp.memLp w).sub (memLp_const p)
  have Bc : Continuous B := ((cψ.continuous_fderiv (by simp)).clm_apply continuous_const).sub continuous_const
  have qc : Continuous q := ((cψ.continuous_fderiv (by simp)).clm_apply continuous_const).sub continuous_const
  have dc : Continuous D := (cχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have xχ : Continuous (fun z => fderiv ℝ χ z (0,1)) := (cχ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨ih,iq,id,ij⟩ := local_gibbs_polynomial_moments a b l h ab lh v χ B q D _ vm cχ.continuous.continuousOn Bc.continuousOn qc.continuousOn dc.continuousOn xχ.continuousOn
  have vi : Integrable (fun z => (v z)^4) μ := by simpa only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using vm.integrable_norm_pow (p:=4) (by decide)
  exact local_gibbs_pair_limit μ v χ H Q D J E W t x p τ k ck ⟨vm.aestronglyMeasurable,sm cχ.continuous.continuousOn⟩
    vi ih iq id ij (ae.mono fun z hz => (CL z hz).trans (le_max_right ..)) (fun n => sm (cw n))
    (fun n => ae.mono fun z hz => (cap n z hz).trans (le_max_left ..)) (sm econt)
    (ae.mono fun z hz => (le_of_tendsto' (limit z hz).abs (fun n => cap n z hz)).trans (le_max_left ..))
    (ae.mono limit) em it ix tc xc bal
end KS.Stability
