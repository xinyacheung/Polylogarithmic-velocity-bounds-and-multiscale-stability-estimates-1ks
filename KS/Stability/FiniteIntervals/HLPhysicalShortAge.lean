import KS.Stability.FiniteIntervals.ProtectedHLProtectedTime
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Uniform two-sided short-age estimate on the true birth interval. -/
theorem finite_HL_physical_short_age :
    ∃ C : ℝ, 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch : ℝ) {a b u v x r : ℝ}, a<b → 0<r → r^2≤1 → 0<a-4*r^4 →
      (∀ t∈Icc (a-4*r^4) b,∀ y∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t y|≤(r^3)⁻¹) →
      x∈Icc u v → b-a≤2*r^4 →
      let H := physicalKSGalileanHeight φ hφ p epoch
      |H b x-finiteProtectedHLValue (H a) u v (b-a) x|≤C*Real.sqrt (b-a)/r^4 := by
  obtain ⟨J,hJ,HJ⟩ := physicalKS_galilean_rectangle_jets_of_protected_amplitude
  refine ⟨2*(2*J+1),by linarith,?_⟩
  intro φ hφ p epoch a b u v x r hab hr hr₁ hpast cap hx age H
  let M := (r^3)⁻¹
  have ha : 0<a := hpast.trans_le (sub_le_self _ (by positivity))
  have jets (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (hy : y∈Icc u v) :
      |physicalKSGalileanVelocity φ hφ p epoch t y|≤M ∧
      |deriv (physicalKSHeightSlope φ hφ t) (y+p*(t-epoch))|≤J/r^4 ∧
      |iteratedDeriv 3 (physicalKSHeightSlope φ hφ t) (y+p*(t-epoch))|≤J/r^6 := by
    refine ⟨cap t ⟨by linarith only [ht.1,pow_nonneg hr.le 4],ht.2⟩ y
      ⟨by linarith only [hy.1,hr.le],by linarith only [hy.2,hr.le]⟩,?_⟩
    have j := HJ φ hφ p epoch hr hr₁ hpast cap t ht y hy
    exact ⟨by simpa only [iteratedDeriv_one] using j 1 (by decide), j 3 (by decide)⟩
  obtain ⟨hS,hT⟩ := physicalKS_galilean_height_rectangle_bounds φ hφ p epoch ha jets
  have time := hT b ⟨hab.le,le_rfl⟩ a ⟨le_rfl,hab.le⟩ x hx
  rw [abs_of_pos (sub_pos.mpr hab)] at time
  obtain ⟨lo,hi⟩ := finiteProtectedHLValue_bounds (sub_pos.mpr hab) (by dsimp [M]; positivity : 0≤M)
    hx (hS a ⟨le_rfl,hab.le⟩)
  have coarse : |H b x-finiteProtectedHLValue (H a) u v (b-a) x| ≤
      (J/r^4+J/r^6+M^2)*(b-a) := by
    apply abs_le.mpr
    change |H b x-H a x|≤_ at time
    constructor <;> nlinarith only [(abs_le.mp time).1,(abs_le.mp time).2,lo,hi,
      mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hab.le)]
  let d := Real.sqrt (b-a)
  have d2 : d^2=b-a := Real.sq_sqrt (sub_nonneg.mpr hab.le)
  have dn : 0≤d := Real.sqrt_nonneg _
  have small : d≤2*r^2 := by
    apply (sq_le_sq₀ dn (by positivity)).mp
    nlinarith only [d2,age,pow_nonneg hr.le 4]
  have scale : (J/r^4+J/r^6+M^2)≤(2*J+1)/r^6 := by
    dsimp [M]; field_simp [hr.ne']
    nlinarith only [mul_le_mul_of_nonneg_left hr₁ (zero_le_one.trans hJ)]
  have fac : b-a≤d*(2*r^2) := by
    calc
      _ = d*d := by rw [←pow_two,d2]
      _ ≤ _ := mul_le_mul_of_nonneg_left small dn
  have step := mul_le_mul scale fac (sub_nonneg.mpr hab.le) (by positivity : 0≤(2*J+1)/r^6)
  apply coarse.trans (step.trans_eq _)
  dsimp only [d]; field_simp [hr.ne']
end KS.Stability