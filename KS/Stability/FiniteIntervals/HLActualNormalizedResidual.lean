import KS.Stability.FiniteIntervals.HLNormalizeResidual
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem finite_HL_actual_normalized_residual (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp t y q m₀ m ρ w M E eps D B : ℝ} (hL : 0<L) (hM : 0≤M)
    (hE : 0≤E) (hw : 0<w) (hp : 0<temp) (heps : 0<eps) (hDB : D≤B)
    (htime : ∀ s∈Icc (t-3*w) (t+3*w),0<epoch+r^4*(L*s)) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let ψ := hLCapTest (F t y) t y q m₀ ρ
    let χ := hLCut t y w
    let W := finiteProtectedHLGibbsWeight ψ F χ temp
    let S := Icc (t-3*w) (t+3*w) ×ˢ Icc (y-3*w) (y+3*w)
    let μ := (volume.restrict (Ioc (t-3*w) (t+3*w))).prod (volume.restrict (Ioc (y-3*w) (y+3*w)))
    let ν := (L^3)⁻¹
    let η := r^2/L
    let e := fun s z => -ν*iteratedDeriv 3 (U s) z-η*deriv (U s) z
    let edge := fun s z => Real.exp ((ψ s z-F s z)/temp)*deriv (χ s) z
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w), |U s z|≤M ∧ |e s z|≤E) →
    (∀ z∈S,|m₀-2*(z.2-y)/ρ-m|≤D ∧ |U z.1 z.2-m|≤2) →
    let A := ∫ z,W z.1 z.2 ∂μ
    let j := fun z : ℝ × ℝ => iteratedDeriv 2 (U z.1) z.2
    let v := fun z : ℝ × ℝ => U z.1 z.2-m
    let er := (∫ z,W z.1 z.2*e z.1 z.2 ∂μ)/A
    let G := temp*ν*((∫ z,W z.1 z.2*(j z)^2 ∂μ)/A)
    let M₄ := (∫ z,W z.1 z.2*(v z)^4 ∂μ)/A
    0<A → ∃ σ : ℝ, |σ|≤1 ∧ D*|er|≤eps*G+(ν/temp^3)*(2*(B^2+4)/(4*eps))*D^2+
       (η/temp)*(3*D^2+M₄)+(∫ z,edge z.1 z.2*(ν*σ*D*j z+η*σ*D*v z) ∂μ)/A := by
  intro F U ψ χ W S μ ν η e edge cap price A j v er G M₄ Ap
  obtain ⟨cw,_,_,_,_,_,_⟩ := finite_HL_cap_weight_regularity (q:=q) (m:=m₀) (ρ:=ρ) (temp:=temp)
    φ hφ hL hM hE hw htime cap
  have H (k) (hk : k≤4) := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=y-3*w) (h:=y+3*w) htime k hk
  have cU := H 0 (by decide)
  simp only [iteratedDeriv_zero] at cU
  have cj : ContinuousOn j S := H 2 (by decide)
  have cv : ContinuousOn v S := cU.sub continuousOn_const
  have cW : ContinuousOn (fun z : ℝ × ℝ => W z.1 z.2) S := cw
  obtain ⟨cψ,_,_,_,_,cχx⟩ := finite_HL_cap_test_continuous (F t y) t y q m₀ ρ w hw
  have cF := finite_HL_joint_height φ hφ hL hM hE htime cap
  have ce : ContinuousOn (Function.uncurry edge) S :=
    (Real.continuous_exp.comp_continuousOn ((cψ.continuousOn.sub cF).div_const temp)).mul cχx.continuousOn
  have ab : t-3*w≤t+3*w := by linarith
  have lh : y-3*w≤y+3*w := by linarith
  have I (f : ℝ × ℝ → ℝ) (cf : ContinuousOn f S) : Integrable f μ :=
    (finite_HL_rectangle_integrals ab lh (Function.curry f) cf).1
  apply finite_HL_normalize_residual μ (fun z => W z.1 z.2) (fun z => e z.1 z.2) j v
    (fun σ z => edge z.1 z.2*(ν*σ*D*j z+η*σ*D*v z)) D eps temp ν η B
    (I _ cW) (I _ (cW.mul (cj.pow 2))) (I _ (cW.mul (cv.pow 4))) Ap
  · intro σ _
    exact I _ (ce.mul ((continuousOn_const.mul cj).add (continuousOn_const.mul cv)))
  · intro σ hs
    exact finite_HL_cap_residual_integral φ hφ hL hM hE hw hp heps hs hDB htime cap price

end KS.Stability
