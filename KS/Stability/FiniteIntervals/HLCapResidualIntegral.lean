import KS.Stability.FiniteIntervals.HLSliceDivergenceBound
import KS.Stability.FiniteIntervals.HLCapWeightRegularity
import KS.Stability.FiniteIntervals.ProtectedHLActualMeanResidual
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Integrated signed residual on the actual cap with its sole spatial
cutoff current. All total derivatives are removed on the actual sides. -/
theorem finite_HL_cap_residual_integral (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp t y q m₀ m ρ w M E eps σ D B : ℝ} (hL : 0<L) (hM : 0≤M)
    (hE : 0≤E) (hw : 0<w) (hp : 0<temp) (heps : 0<eps) (hσ : |σ|≤1) (hDB : D≤B)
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
    (∫ z,σ*D*W z.1 z.2*e z.1 z.2 ∂μ)≤
      ∫ z,eps*temp*ν*W z.1 z.2*(iteratedDeriv 2 (U z.1) z.2)^2+
        (ν/temp^3)*(2*(B^2+4)/(4*eps))*W z.1 z.2*D^2+
        (η/temp)*W z.1 z.2*(3*D^2+(U z.1 z.2-m)^4)+
        edge z.1 z.2*(ν*σ*D*iteratedDeriv 2 (U z.1) z.2+η*σ*D*(U z.1 z.2-m)) ∂μ := by
  intro F U ψ χ W S μ ν η e edge cap price
  obtain ⟨cw,_,_,wC,_,_,wbd⟩ := finite_HL_cap_weight_regularity (q:=q) (m:=m₀) (ρ:=ρ) (temp:=temp)
    φ hφ hL hM hE hw htime cap
  have H (k) (hk : k≤4) := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=y-3*w) (h:=y+3*w) htime k hk
  have cU := H 0 (by decide)
  have c₁ := H 1 (by decide)
  simp only [iteratedDeriv_zero] at cU
  simp only [iteratedDeriv_one] at c₁
  have c₂ := H 2 (by decide)
  have ce : ContinuousOn (Function.uncurry e) S :=
    ((continuousOn_const (c:= -ν)).mul (H 3 (by decide))).sub ((continuousOn_const (c:=η)).mul c₁)
  obtain ⟨cψ,_,_,_,_,cχx⟩ := finite_HL_cap_test_continuous (F t y) t y q m₀ ρ w hw
  have cF := finite_HL_joint_height φ hφ hL hM hE htime cap
  have cedge : ContinuousOn (Function.uncurry edge) S :=
    (Real.continuous_exp.comp_continuousOn ((cψ.continuousOn.sub cF).div_const temp)).mul cχx.continuousOn
  let K := fun s z => -(ν*σ*D)*(W s z*iteratedDeriv 2 (U s) z)-(η*σ*D)*(W s z*(U s z-m))
  have C₁ := (continuousOn_const (c:=σ*D)).mul cw |>.mul ce
  have C₂ := (((continuousOn_const (c:=eps*temp*ν)).mul cw |>.mul (c₂.pow 2)).add
    (((continuousOn_const (c:=(ν/temp^3)*(2*(B^2+4)/(4*eps)))).mul cw).mul (continuousOn_const (c:=D^2)))).add
      (((continuousOn_const (c:=η/temp)).mul cw).mul ((continuousOn_const (c:=3*D^2)).add ((cU.sub (continuousOn_const (c:=m))).pow 4)))
  have C₃ := cedge.mul (((continuousOn_const (c:=ν*σ*D)).mul c₂).add ((continuousOn_const (c:=η*σ*D)).mul (cU.sub (continuousOn_const (c:=m)))))
  apply finite_HL_slice_divergence_bound (show t-3*w≤t+3*w by linarith) (show y-3*w≤y+3*w by linarith)
    (fun s z => σ*D*W s z*e s z)
    (fun s z => eps*temp*ν*W s z*(iteratedDeriv 2 (U s) z)^2+
      (ν/temp^3)*(2*(B^2+4)/(4*eps))*W s z*D^2+
      (η/temp)*W s z*(3*D^2+(U s z-m)^4)+edge s z*(ν*σ*D*iteratedDeriv 2 (U s) z+η*σ*D*(U s z-m)))
    K C₁ ((C₂.add C₃).congr (by rintro ⟨s,z⟩ _; rfl))
  · intro s hs
    have hu := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (htime s hs)
    have h₀ : ContDiff ℝ 1 (U s) := hu.of_le (by norm_num)
    have h₂ : ContDiff ℝ 1 (iteratedDeriv 2 (U s)) := by
      rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
      exact (show ContDiff ℝ 3 (U s) from hu.of_le (by norm_num)).deriv'.deriv'
    exact (contDiff_const.mul ((wC s hs).mul h₂)).sub (contDiff_const.mul ((wC s hs).mul (h₀.sub contDiff_const)))
  · intro s _
    have Z : W s (y-3*w)=0 ∧ W s (y+3*w)=0 := wbd s
    dsimp only [K]; rw [Z.1,Z.2]; ring
  · intro s hs z hz
    obtain ⟨_,_,C⟩ := HL_cut_derivatives
    obtain ⟨cpos,_,ct,cx,_⟩ := C hw t y s z
    obtain ⟨pt,px,_⟩ := finite_HL_cap_test_jets (F t y) t y q m₀ ρ s z
    obtain ⟨ps,uv⟩ := price (s,z) ⟨hs,hz⟩
    have P := physicalKS_finiteProtectedHL_actual_mean_residual (m:=m) (B:=B)
      (p:=p) (x₀:=x₀) φ hφ hL (htime s hs) hp heps ψ χ (fun z => m₀-2*(z-y)/ρ) cpos pt px ct.differentiableAt.hasDerivAt cx.differentiableAt.hasDerivAt hσ ps uv hDB
    have eq := finiteProtectedHLSlowHeight_linear_residual φ hφ (p:=p) (x₀:=x₀) hL (htime s hs) z
    dsimp only at P eq
    rw [←eq] at P
    have hu := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (htime s hs)
    have d₂ : DifferentiableAt ℝ (iteratedDeriv 2 (U s)) z := hu.differentiable_iteratedDeriv 2 (by decide) z
    have d₀ : DifferentiableAt ℝ (U s) z := hu.differentiable (by norm_num) z
    have dw := (wC s hs).differentiable (by norm_num) z
    have f₁ := dw.mul d₂
    have f₂ := dw.mul (d₀.sub_const m)
    have dk := ((f₁.hasDerivAt.const_mul (-(ν*σ*D))).fun_sub (f₂.hasDerivAt.const_mul (η*σ*D))).deriv
    change deriv (K s) z=_ at dk
    rw [dk]
    dsimp only [W,ψ,χ,U,F,ν,η,e,edge] at P ⊢
    simp only [Pi.mul_def] at P ⊢
    convert P using 1; ring
end KS.Stability



