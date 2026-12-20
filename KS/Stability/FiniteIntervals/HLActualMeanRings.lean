import KS.Stability.FiniteIntervals.HLProductRingCurrents
import KS.Stability.FiniteIntervals.HLActualAveragedContact
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Both mean-current errors on the actual cap, before the mean or its
variance has been estimated. The bound is uniform in the true KS height. -/
theorem finite_HL_actual_mean_rings :
    ∃ K : ℝ, 0≤K ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp t y m₀ q ρ w E drop c : ℝ}, 0<L → 0≤E → 0<w → w≤1 → 0<temp → 0<c →
    (∀ s∈Icc (t-3*w) (t+3*w),0<epoch+r^4*(L*s)) →
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let ψ := hLCapTest (F t y) t y q m₀ ρ
    let χ := hLCut t y w
    let W := fun z : ℝ × ℝ => finiteProtectedHLGibbsWeight ψ F χ temp z.1 z.2
    let ζ := fun z : ℝ × ℝ => Real.exp ((ψ z.1 z.2-F z.1 z.2)/temp)
    let e := fun s z => -(L^3)⁻¹*iteratedDeriv 3 (U s) z-(r^2/L)*deriv (U s) z
    let μ := (volume.restrict (Ioc (t-3*w) (t+3*w))).prod (volume.restrict (Ioc (y-3*w) (y+3*w)))
    let A := ∫ z,W z ∂μ
    let Ex := ∫ z,ζ z*deriv (χ z.1) z.2 ∂μ
    let Et := ∫ z,ζ z*deriv (fun s => χ s z.2) z.1 ∂μ
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w), |U s z|≤1 ∧ |e s z|≤E) →
    c*temp^2≤A → 4*temp*Real.log (1/temp)≤drop →
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w),
        deriv (fun v => χ v z) s≠0 ∨ deriv (χ s) z≠0 → ψ s z-F s z≤ -drop) →
    |Ex|/A≤(36*K/c)*temp^2 ∧ |Et|/A≤(36*K/c)*temp^2 := by
  obtain ⟨K,hK,rule⟩ := finite_HL_product_ring_currents
  refine ⟨K,hK,?_⟩
  intro φ hφ p epoch x₀ r L temp t y m₀ q ρ w E drop c hL hE hw w₁ hp hc htime F U ψ χ W ζ e μ A Ex Et cap mass floor data
  obtain ⟨cψ,cχ,_,_,ct,cx⟩ := finite_HL_cap_test_continuous (F t y) t y q m₀ ρ w hw
  have cF := finite_HL_joint_height φ hφ hL zero_le_one hE htime cap
  let S := Icc (t-3*w) (t+3*w) ×ˢ Icc (y-3*w) (y+3*w)
  have cζ : ContinuousOn ζ S := Real.continuous_exp.comp_continuousOn ((cψ.continuousOn.sub cF).div_const temp)
  have cW : ContinuousOn W S := cζ.mul cχ.continuousOn
  have B (a b : ℝ) (ab : |a|+|b|≤1) := rule (M:=1) hw w₁ hp hc zero_le_one F ψ
    (fun _ _ => a) (fun _ _ => b) cW
    (cζ.mul ((ct.continuousOn.mul continuousOn_const).add (cx.continuousOn.mul continuousOn_const))) mass floor
    (fun s hs z hz nz => ⟨data s hs z hz nz,ab⟩)
  constructor
  · simpa only [mul_zero,zero_add,mul_one] using B 0 1 (by norm_num)
  · simpa only [mul_zero,add_zero,mul_one] using B 1 0 (by norm_num)
end KS.Stability
