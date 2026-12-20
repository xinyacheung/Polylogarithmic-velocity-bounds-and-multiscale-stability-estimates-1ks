import KS.Stability.FiniteIntervals.HLNormalizeEntropy
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem finite_HL_actual_normalized_entropy (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp t y q m₀ m ρ w M E eps V D B C : ℝ} (hL : 0<L) (hM : 0≤M)
    (hE : 0≤E) (hw : 0<w) (hρ : 0<ρ) (hp : 0<temp) (heps : 0<eps) (hV : 0≤V) (hDB : D≤B) (hB : 1≤B)
    (curv : |temp*(-2/ρ)|≤C*D^2) (htime : ∀ s∈Icc (t-3*w) (t+3*w),0<epoch+r^4*(L*s)) :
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
    let psix := fun (_s z : ℝ) => m₀-2*(z-y)/ρ
    let v := fun s z => U s z-m
    let cost := (ν/temp^3)*finiteProtectedHLFourthCostCoefficient B C eps+4*η/temp
    let cov := fun s z => W s z*((q-2*(s-t)/ρ+m*psix s z-m^2/2)*((v s z)^2-V)/2+(psix s z-m)*(v s z)^3/3)
    let f := fun s z => temp*((v s z)^2-V)/2
    let g := fun s z => temp*(finiteProtectedHLEntropyFlux (U s z) m-finiteProtectedHLEntropyStress (U s) ν η m z-m*V/2)-
      hLPressureFlux (U s) (psix s) z m V D ν η eps temp
    let R := fun s z => Real.exp ((ψ s z-F s z)/temp)*(deriv (fun j => χ j z) s*f s z+deriv (χ s) z*g s z)
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w), |U s z|≤M ∧ |e s z|≤E) →
    (∀ z∈S,|psix z.1 z.2-m|≤D ∧ |v z.1 z.2|≤2) →
    let A := ∫ z,W z.1 z.2 ∂μ
    let j := fun z : ℝ × ℝ => iteratedDeriv 2 (U z.1) z.2
    let G := temp*ν*((∫ z,W z.1 z.2*(j z)^2 ∂μ)/A)
    let M₄ := (∫ z,W z.1 z.2*(v z.1 z.2)^4 ∂μ)/A
    0<A → V=(∫ z,W z.1 z.2*(v z.1 z.2)^2 ∂μ)/A →
    M₄/12+V^2/4+(1-5*eps)*G≤(∫ z,cov z.1 z.2 ∂μ)/A+cost*(D^2+M₄+V^2)+
      (temp*η^2/(4*eps*ν))*V+(∫ z,R z.1 z.2 ∂μ)/A := by
  intro F U ψ χ W S μ ν η e psix v cost cov f g R cap price A j G M₄ Ap variance
  have ab : t-3*w≤t+3*w := by linarith
  have lh : y-3*w≤y+3*w := by linarith
  obtain ⟨cw,_,_,_,_,_,_⟩ := finite_HL_cap_weight_regularity (q:=q) (m:=m₀) (ρ:=ρ) (temp:=temp)
    φ hφ hL hM hE hw htime cap
  obtain ⟨cψ,_,cψt,cψx,cχt,cχx⟩ := finite_HL_cap_test_continuous (F t y) t y q m₀ ρ w hw
  have cF := finite_HL_joint_height φ hφ hL hM hE htime cap
  let ζ := fun s z => Real.exp ((ψ s z-F s z)/temp)
  let edge := fun s z => ζ s z*deriv (χ s) z
  have cζ : ContinuousOn (Function.uncurry ζ) S := Real.continuous_exp.comp_continuousOn ((cψ.continuousOn.sub cF).div_const temp)
  have ce : ContinuousOn (Function.uncurry edge) S := cζ.mul cχx.continuousOn
  have H (k) (hk : k≤4) := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=y-3*w) (h:=y+3*w) htime k hk
  have cU := H 0 (by decide)
  have c₁ := H 1 (by decide)
  simp only [iteratedDeriv_zero] at cU
  simp only [iteratedDeriv_one] at c₁
  have c₂ := H 2 (by decide)
  have cv : ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2) S := cU.sub continuousOn_const
  have cps : ContinuousOn (fun z : ℝ × ℝ => psix z.1 z.2) S := cψx.continuousOn
  have cpt : ContinuousOn (fun z : ℝ × ℝ => q-2*(z.1-t)/ρ) S := cψt.continuousOn
  have cWt : ContinuousOn (fun z : ℝ × ℝ => W z.1 z.2) S := cw
  obtain ⟨cJ,cQ⟩ := finite_HL_pressure_flux_joint (u:=U) (psix:=psix) m V D ν η eps temp cU c₁ c₂ (H 3 (by decide)) cps
  have cCov : ContinuousOn (fun z : ℝ × ℝ => cov z.1 z.2) S := by
    dsimp only [cov]
    fun_prop (disch := assumption)
  have cR : ContinuousOn (fun z : ℝ × ℝ => R z.1 z.2) S :=
    cζ.mul ((cχt.continuousOn.mul ((continuousOn_const.mul ((cv.pow 2).sub continuousOn_const)).div_const 2)).add
      (cχx.continuousOn.mul ((continuousOn_const.mul cQ).sub cJ)))
  have I (f : ℝ × ℝ → ℝ) (cf : ContinuousOn f S) : Integrable f μ :=
    (finite_HL_rectangle_integrals ab lh (Function.curry f) cf).1
  have rule := finite_HL_normalize_entropy μ (fun z => W z.1 z.2) j (fun z => v z.1 z.2)
    (fun z => cov z.1 z.2) (fun z => R z.1 z.2) eps temp ν cost (temp*η^2/(4*eps*ν)) D
    (I _ cWt) (I _ (cWt.mul (c₂.pow 2))) (I _ (cWt.mul (cv.pow 4))) (I _ (cWt.mul (cv.pow 2)))
    (I _ cCov) (I _ cR) Ap
  dsimp only at rule
  change V=(∫ z,W z.1 z.2*(v z.1 z.2)^2 ∂μ)/(∫ z,W z.1 z.2 ∂μ) at variance
  rw [←variance] at rule
  apply rule
  exact finite_HL_actual_cap_entropy_integral φ hφ hL hM hE hw hρ hp heps hV hDB hB curv htime cap price

end KS.Stability
