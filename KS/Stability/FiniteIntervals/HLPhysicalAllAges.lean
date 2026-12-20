import KS.Stability.FiniteIntervals.HLPhysicalShortAge
import KS.Stability.FiniteIntervals.HLPhysicalLongAge
import KS.Stability.FiniteIntervals.HLCommonBirthComparison
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Uniform upper comparison for every positive duration, on an arbitrary
fixed physical parent frame and the same finite birth interval. -/
theorem finite_HL_physical_all_age_upper :
    ∃ C : ℝ, 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch a b u v x r : ℝ), a<b → 0<r → r≤1 → 0<a-4*r^4 →
      (∀ t∈Icc (a-4*r^4) b,∀ y∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t y|≤(r^3)⁻¹) →
      x∈Ioo (u+3*(b-a)/r^3) (v-3*(b-a)/r^3) →
      let H := physicalKSGalileanHeight φ hφ p epoch
      H b x-finiteProtectedHLValue (H a) u v (b-a) x≤C*Real.sqrt (b-a)/r^4 := by
  obtain ⟨B,hB,short⟩ := finite_HL_physical_short_age
  let K := 2*(1+rayKernelCost 3+rayKernelCost 1)
  refine ⟨max B K,hB.trans (le_max_left ..),?_⟩
  intro φ hφ p epoch a b u v x r hab hr hr₁ hpast cap hx H
  have cmp (c : ℝ) (h : c≤max B K) : c*Real.sqrt (b-a)/r^4≤max B K*Real.sqrt (b-a)/r^4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) (pow_nonneg hr.le _)
  have ha := hpast.trans_le (sub_le_self a (by positivity : 0≤4*r^4))
  rcases le_total (b-a) (2*r^4) with age|age
  · have pad : 0≤3*(b-a)/r^3 := by positivity
    have e := short φ hφ p epoch hab hr (by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁),hr₁]) hpast cap
      (show x∈Icc u v from ⟨by linarith only [hx.1,pad],by linarith only [hx.2,pad]⟩) age
    exact (le_abs_self _).trans (e.trans (cmp _ (le_max_left ..)))
  · have small (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (hy : y∈Icc u v) :=
      cap t ⟨(sub_le_self a (by positivity : 0≤4*r^4)).trans ht.1,ht.2⟩ y
        ⟨by linarith only [hy.1,hr],by linarith only [hy.2,hr]⟩
    exact (finite_HL_physical_long_age φ hφ p epoch a b u v x r ha hr hr₁ age hx small).trans
      (cmp _ (le_max_right ..))
/-- Uniform two neighboring upper estimates feed the same finite birth value.
Only the central lower estimate enters the discrete velocity jump. -/
theorem finite_HL_physical_all_age_adjacent :
    ∃ C : ℝ, 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch a b u v x r h E : ℝ), a<b → 0<r → r≤1 → 0<a-4*r^4 → 0<h →
      (∀ t∈Icc (a-4*r^4) b,∀ y∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t y|≤(r^3)⁻¹) →
      x∈Ioo (u+3*(b-a)/r^3+h) (v-3*(b-a)/r^3-h) →
      let H := physicalKSGalileanHeight φ hφ p epoch
      finiteProtectedHLValue (H a) u v (b-a) x-H b x≤E →
      (H b (x+h)-H b x)/h-(H b x-H b (x-h))/h≤
        h/(b-a)+2*(E+C*Real.sqrt (b-a)/r^4)/h := by
  obtain ⟨C,hC,upper⟩ := finite_HL_physical_all_age_upper
  refine ⟨C,hC,?_⟩
  intro φ hφ p epoch a b u v x r h E hab hr hr₁ hp hh cap hx H lower
  have ha := hp.trans_le (sub_le_self a (by positivity : 0≤4*r^4))
  have hc : Continuous (H a) := continuous_iff_continuousAt.mpr (fun z =>
    (hasDerivAt_physicalKSGalileanHeight_space φ hφ p epoch a z ha).continuousAt)
  have pad : 0≤3*(b-a)/r^3 := by positivity
  have uv : u≤v := by linarith only [hx.1,hx.2,hh,pad]
  have sides (z : ℝ) (hz : z∈Ioo (u+3*(b-a)/r^3) (v-3*(b-a)/r^3)) :=
    upper φ hφ p epoch a b u v z r hab hr hr₁ hp cap hz
  exact finite_HL_common_birth_slope hc uv (sub_pos.mpr hab) hh lower
    (sides (x+h) ⟨by linarith only [hx.1,hh],by linarith only [hx.2]⟩)
    (sides (x-h) ⟨by linarith only [hx.1],by linarith only [hx.2,hh]⟩)
end KS.Stability