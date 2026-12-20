import KS.Stability.FiniteIntervals.HLTrueMovingMass
import KS.Stability.FiniteIntervals.HLKernelCore
import KS.Stability.PhysicalSpace.ActualNormalizedCutoffFourier
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Central unweighted square mass over the true moving rectangle. In
coordinates moving with v the final space interval stays fixed at [-1,1]. -/
theorem finite_HL_true_rectangle_mass (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L a l h v D E : ℝ) (hL : 0<L) (ha : a<0) (hs : 0<s+r^4*(L*a))
    (hl : l≤ -10) (hh : 10≤h) (hv : |v|≤1) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
    let H := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    (∀ t∈Icc (0:ℝ) 2,∀ x∈Icc l h,|U t x|≤1) →
    (∀ y∈Icc (-10:ℝ) 10,∀ w∈Icc (-10:ℝ) 10,|H 0 y-H 0 w-v*(y-w)|≤D) →
    (∀ y∈Icc (-6:ℝ) 6,finiteProtectedHLValue (H 0) l h 2 y-H 2 y≤E) →
    (∫ t in (0:ℝ)..2,∫ y in (-1:ℝ)..1,(U t (v*t+y)-v)^2)≤
      16*(D+E+2*((L^3)⁻¹*(rayKernelCost 3/4^3)+(r^2/L)*(rayKernelCost 1/4))) := by
  intro U H cap osc lower
  have P := finite_HL_true_moving_mass φ hφ p s x₀ r L a l h v D E hL ha hs hl hh hv cap osc lower
  let box := Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1
  let F := fun t y => (U t (v*t+y)-v)^2
  let G := fun t z => rayKernel z*(F t (4*z)/2)
  have pos (t : ℝ) (ht : 0≤t) : 0<s+r^4*(L*t) := by
    apply hs.trans_le; gcongr; exact ha.le.trans ht
  have J := physicalKS_normalized_jet_joint φ hφ p s x₀ r 0 (by decide)
  simp only [iteratedDeriv_zero] at J
  have joint (c : ℝ) : ContinuousOn (fun z : ℝ × ℝ => F z.1 (c*z.2)) box := by
    let Y := fun z : ℝ × ℝ => (L*z.1,L*(v*z.1+c*z.2))
    have cont := J.comp (f:=Y) (by dsimp [Y]; fun_prop : Continuous Y).continuousOn
      (show MapsTo Y box {z : ℝ × ℝ | 0<s+r^4*z.1} from fun w hw => pos w.1 hw.1.1)
    exact (cont.sub (continuousOn_const (c:=v))).pow 2
  have cj : ContinuousOn (Function.uncurry F) box := by
    exact (joint 1).congr (fun w _ => by rcases w with ⟨t,z⟩; simp [Function.uncurry,one_mul])
  have K : Continuous rayKernel := by unfold rayKernel; fun_prop
  have cg : ContinuousOn (Function.uncurry G) box :=
    (K.comp continuous_snd).continuousOn.mul ((joint 4).div_const 2)
  have integ (f : ℝ → ℝ → ℝ) (cf : ContinuousOn (Function.uncurry f) box) :
      IntervalIntegrable (fun t => ∫ z in (-1:ℝ)..1,f t z) volume 0 2 := by
    have I : Integrable (Function.uncurry f) ((volume.restrict (Ioc (0:ℝ) 2)).prod (volume.restrict (Ioc (-1:ℝ) 1))) := by
      rw [Measure.prod_restrict,←Measure.volume_eq_prod]
      exact (cf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ)≤2),intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
    exact I.integral_prod_left
  have comp (t : ℝ) (ht : t∈Icc (0:ℝ) 2) : (∫ y in (-1:ℝ)..1,F t y)≤16*(∫ z in (-1:ℝ)..1,G t z) := by
    have cf : Continuous (F t) := (((finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (pos t ht.1)).continuous.comp
      (by fun_prop : Continuous (fun y : ℝ => v*t+y))).sub continuous_const).pow 2
    have W := finite_HL_kernel_core (F t) cf (fun _ _ => sq_nonneg _)
    have id : G t = fun z => (rayKernel z*F t (4*z))/2 := by funext z; dsimp [G]; ring
    rw [id,intervalIntegral.integral_div]
    linarith only [W]
  have pre := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤2) (integ F cj)
    ((integ G cg).const_mul 16) comp
  rw [intervalIntegral.integral_const_mul] at pre
  exact pre.trans (mul_le_mul_of_nonneg_left P (by norm_num))
end KS.Stability
