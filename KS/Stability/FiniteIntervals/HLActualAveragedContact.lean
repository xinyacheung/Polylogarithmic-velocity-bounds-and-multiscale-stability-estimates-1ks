import KS.Stability.FiniteIntervals.HLActualCapCurrents
import KS.Stability.FiniteIntervals.HLCapTestContinuous
import KS.Stability.FiniteIntervals.HLAverageContactBound
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- The averaged HJ deficit and the mean-slope comparison on the concrete
cap. All moments, cutoff currents, and physical pressure use one weight. -/
theorem finite_HL_actual_averaged_contact (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp t y m₀ D ρ w E : ℝ} (hL : 0<L) (hE : 0≤E) (hρ : 0<ρ)
    (hw : 0<w) (hp : 0<temp) (mb : |m₀|≤1)
    (htime : ∀ s∈Icc (t-3*w) (t+3*w),0<epoch+r^4*(L*s)) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let ψ := hLCapTest (F t y) t y (-(m₀^2/2)-D) m₀ ρ
    let χ := hLCut t y w
    let W := fun z : ℝ × ℝ => finiteProtectedHLGibbsWeight ψ F χ temp z.1 z.2
    let ζ := fun z : ℝ × ℝ => Real.exp ((ψ z.1 z.2-F z.1 z.2)/temp)
    let e := fun s z => -(L^3)⁻¹*iteratedDeriv 3 (U s) z-(r^2/L)*deriv (U s) z
    let μ := (volume.restrict (Ioc (t-3*w) (t+3*w))).prod (volume.restrict (Ioc (y-3*w) (y+3*w)))
    let A := ∫ z,W z ∂μ
    let m := (∫ z,W z*U z.1 z.2 ∂μ)/A
    let V := (∫ z,W z*(U z.1 z.2-m)^2 ∂μ)/A
    let Ex := ∫ z,ζ z*deriv (χ z.1) z.2 ∂μ
    let Et := ∫ z,ζ z*deriv (fun s => χ s z.2) z.1 ∂μ
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w), |U s z|≤1 ∧ |e s z|≤E) →
    0<A → |m|≤1 ∧ |m-m₀|≤6*w/ρ+temp*|Ex|/A ∧
      D≤V/2+2*(6*w/ρ)+|(∫ z,W z*e z.1 z.2 ∂μ)/A|+temp*(|Ex|+|Et|)/A := by
  intro F U ψ χ W ζ e μ A m V Ex Et cap Ap
  let S := Icc (t-3*w) (t+3*w) ×ˢ Icc (y-3*w) (y+3*w)
  have ab : t-3*w≤t+3*w := by linarith
  have lh : y-3*w≤y+3*w := by linarith
  have I (f : ℝ × ℝ → ℝ) (cf : ContinuousOn f S) : Integrable f μ :=
    (finite_HL_rectangle_integrals ab lh (Function.curry f) cf).1
  have ae : ∀ᵐ z ∂μ,z∈S := by
    dsimp only [μ]; rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono
      (fun z hz => ⟨Ioc_subset_Icc_self hz.1,Ioc_subset_Icc_self hz.2⟩)
  obtain ⟨cψ,cχ,_,_,cχt,cχx⟩ := finite_HL_cap_test_continuous (F t y) t y (-(m₀^2/2)-D) m₀ ρ w hw
  have cF := finite_HL_joint_height φ hφ hL zero_le_one hE htime cap
  have cζ : ContinuousOn ζ S := Real.continuous_exp.comp_continuousOn ((cψ.continuousOn.sub cF).div_const temp)
  have cW : ContinuousOn W S := cζ.mul cχ.continuousOn
  have H (k) (hk : k≤4) := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=y-3*w) (h:=y+3*w) htime k hk
  have cU := H 0 (by decide)
  have c₁ := H 1 (by decide)
  simp only [iteratedDeriv_zero] at cU
  simp only [iteratedDeriv_one] at c₁
  have ce : ContinuousOn (Function.uncurry e) S :=
    ((continuousOn_const (c:= -(L^3)⁻¹)).mul (H 3 (by decide))).sub ((continuousOn_const (c:=r^2/L)).mul c₁)
  let dt := fun z : ℝ × ℝ => -(2*(z.1-t)/ρ)
  let dx := fun z : ℝ × ℝ => -(2*(z.2-y)/ρ)
  have ct : Continuous dt := by dsimp [dt]; fun_prop
  have cx : Continuous dx := by dsimp [dx]; fun_prop
  have bound (z v : ℝ) (hz : z∈Icc (v-3*w) (v+3*w)) : |-(2*(z-v)/ρ)|≤6*w/ρ := by
    rw [abs_neg,abs_div,abs_of_pos hρ,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ hρ.le
    have H := abs_le.mpr (show -(3*w)≤z-v ∧ z-v≤3*w from ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)
    linarith only [H]
  obtain ⟨T,X⟩ := finite_HL_actual_cap_currents (q:=-(m₀^2/2)-D) (m:=m₀) (ρ:=ρ) (temp:=temp)
    φ hφ hL zero_le_one hE hw htime cap
  apply finite_HL_average_contact_bound μ W (Function.uncurry U) (Function.uncurry e) dt dx
    (fun z => ζ z*deriv (fun s => χ s z.2) z.1) (fun z => ζ z*deriv (χ z.1) z.2) temp m₀ D _
    (I _ cW) (I _ (cW.mul cU)) (I _ (cW.mul (cU.pow 2))) (I _ (cW.mul ce))
    (I _ (cW.mul ct.continuousOn)) (I _ (cW.mul cx.continuousOn))
    (I _ (cζ.mul cχt.continuousOn)) (I _ (cζ.mul cχx.continuousOn))
    (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg hLUnitBump.nonneg hLUnitBump.nonneg))
    Ap hp (ae.mono fun z hz _ => (cap z.1 hz.1 z.2 hz.2).1) mb
    (ae.mono fun z hz _ => bound _ _ hz.1) (ae.mono fun z hz _ => bound _ _ hz.2)
  · change (∫ z,W z*((-(m₀^2/2)-D)-2*(z.1-t)/ρ+(U z.1 z.2)^2/2-e z.1 z.2)/temp+ζ z*deriv (fun s => χ s z.2) z.1 ∂μ)=0 at T
    simpa only [dt,Function.uncurry,sub_eq_add_neg] using T
  · change (∫ z,W z*(m₀-2*(z.2-y)/ρ-U z.1 z.2)/temp+ζ z*deriv (χ z.1) z.2 ∂μ)=0 at X
    simpa only [dx,Function.uncurry,sub_eq_add_neg] using X
end KS.Stability

