import KS.Stability.FiniteIntervals.HLActualCapCurrents
import KS.Stability.FiniteIntervals.HLCapTestContinuous
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem finite_HL_cap_weight_regularity (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp t y q m ρ w M E : ℝ} (hL : 0<L) (hM : 0≤M) (hE : 0≤E) (hw : 0<w)
    (htime : ∀ s∈Icc (t-3*w) (t+3*w),0<epoch+r^4*(L*s)) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let ψ := hLCapTest (F t y) t y q m ρ
    let χ := hLCut t y w
    let W := finiteProtectedHLGibbsWeight ψ F χ temp
    let S := Icc (t-3*w) (t+3*w) ×ˢ Icc (y-3*w) (y+3*w)
    let e := fun s z => -(L^3)⁻¹*iteratedDeriv 3 (U s) z-(r^2/L)*deriv (U s) z
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w), |U s z|≤M ∧ |e s z|≤E) →
    ContinuousOn (Function.uncurry W) S ∧
    ContinuousOn (fun z : ℝ × ℝ => deriv (fun s => W s z.2) z.1) S ∧
    ContinuousOn (fun z : ℝ × ℝ => deriv (W z.1) z.2) S ∧
    (∀ s∈Icc (t-3*w) (t+3*w), ContDiff ℝ 1 (W s)) ∧
    (∀ z∈S,DifferentiableAt ℝ (fun s => W s z.2) z.1) ∧
    (∀ z,W (t-3*w) z=0 ∧ W (t+3*w) z=0) ∧ (∀ s,W s (y-3*w)=0 ∧ W s (y+3*w)=0) := by
  intro F U ψ χ W S e cap
  have H (k) (hk : k≤4) := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=y-3*w) (h:=y+3*w) htime k hk
  have cU := H 0 (by decide)
  have c₁ := H 1 (by decide)
  simp only [iteratedDeriv_zero] at cU
  simp only [iteratedDeriv_one] at c₁
  obtain ⟨cψ,cχ,cψt,cψx,cχt,cχx⟩ := finite_HL_cap_test_continuous (F t y) t y q m ρ w hw
  have cF := finite_HL_joint_height φ hφ hL hM hE htime cap
  have cζ := Real.continuous_exp.comp_continuousOn ((cψ.continuousOn.sub cF).div_const temp)
  have cW : ContinuousOn (Function.uncurry W) S := cζ.mul cχ.continuousOn
  obtain ⟨_,_,C⟩ := HL_cut_derivatives
  have jets (s) (hs : s∈Icc (t-3*w) (t+3*w)) (z : ℝ) := by
    obtain ⟨T,X,_⟩ := finite_HL_cap_test_jets (F t y) t y q m ρ s z
    obtain ⟨_,_,Ct,Cx,_⟩ := C hw t y s z
    exact physicalKS_finiteProtectedHL_gibbs_weight_derivatives φ hφ (p:=p) (x₀:=x₀) (temp:=temp)
      hL (htime s hs) ψ χ T X Ct.differentiableAt.hasDerivAt Cx.differentiableAt.hasDerivAt
  obtain ⟨Bt,Bx⟩ := finite_HL_cut_boundary t y w hw
  refine ⟨cW,?_,?_,?_,fun z hz => (jets z.1 hz.1 z.2).1.differentiableAt,?_,?_⟩
  · apply (((cW.mul (((cψt.continuousOn.add ((cU.pow 2).div_const 2)).add (continuousOn_const.mul (H 3 (by decide)))).add
      (continuousOn_const.mul c₁))).div_const temp).add (cζ.mul cχt.continuousOn)).congr
    intro z hz; exact (jets z.1 hz.1 z.2).1.deriv
  · apply (((cW.mul (cψx.continuousOn.sub cU)).div_const temp).add (cζ.mul cχx.continuousOn)).congr
    intro z hz; exact (jets z.1 hz.1 z.2).2.deriv
  · intro s hs
    have dF (z) : HasDerivAt (F s) (U s z) z := hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ hL (htime s hs) z
    have HF : ContDiff ℝ 1 (F s) := contDiff_one_iff_deriv.mpr ⟨fun z => (dF z).differentiableAt,
      (finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (htime s hs)).continuous.congr (fun z => (dF z).deriv.symm)⟩
    have cB : ContDiff ℝ 1 (hLUnitBump : ℝ → ℝ) := hLUnitBump.contDiff
    change ContDiff ℝ 1 (fun z => Real.exp ((F t y+q*(s-t)+m*(z-y)-((s-t)^2+(z-y)^2)/ρ-F s z)/temp)*
      (hLUnitBump ((s-t)/w)*hLUnitBump ((z-y)/w)))
    fun_prop
  · intro z; dsimp only [W,finiteProtectedHLGibbsWeight,χ]; rw [(Bt z).1,(Bt z).2,mul_zero,mul_zero]; trivial
  · intro s; dsimp only [W,finiteProtectedHLGibbsWeight,χ]; rw [(Bx s).1,(Bx s).2,mul_zero,mul_zero]; trivial
end KS.Stability
