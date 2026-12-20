import KS.Stability.FiniteIntervals.HLTrueMeanCurrent
import KS.Stability.FiniteIntervals.HLJointHeight
import KS.Stability.FiniteIntervals.HLCapTestJets
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- On the explicit compact cap, both actual mean balances hold with no
auxiliary integrability, boundary flux, or partial-derivative hypotheses. -/
theorem finite_HL_actual_cap_currents (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp t y q m ρ w M E : ℝ} (hL : 0<L) (hM : 0≤M) (hE : 0≤E) (hw : 0<w)
    (htime : ∀ s∈Icc (t-3*w) (t+3*w),0<epoch+r^4*(L*s)) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let ψ := hLCapTest (F t y) t y q m ρ
    let χ := hLCut t y w
    let W := finiteProtectedHLGibbsWeight ψ F χ temp
    let ζ := fun s z => Real.exp ((ψ s z-F s z)/temp)
    let e := fun s z => -(L^3)⁻¹*iteratedDeriv 3 (U s) z-(r^2/L)*deriv (U s) z
    let μ := (volume.restrict (Ioc (t-3*w) (t+3*w))).prod (volume.restrict (Ioc (y-3*w) (y+3*w)))
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w), |U s z|≤M ∧ |e s z|≤E) →
    (∫ v,W v.1 v.2*(q-2*(v.1-t)/ρ+(U v.1 v.2)^2/2-e v.1 v.2)/temp+
      ζ v.1 v.2*deriv (fun s => χ s v.2) v.1 ∂μ)=0 ∧
    (∫ v,W v.1 v.2*(m-2*(v.2-y)/ρ-U v.1 v.2)/temp+ζ v.1 v.2*deriv (χ v.1) v.2 ∂μ)=0 := by
  intro F U ψ χ W ζ e μ cap
  let ψt := fun (s _z : ℝ) => q-2*(s-t)/ρ
  let ψx := fun (_s z : ℝ) => m-2*(z-y)/ρ
  let χt := fun (s z : ℝ) => deriv (fun v => χ v z) s
  let χx := fun (s z : ℝ) => deriv (χ s) z
  have ab : t-3*w≤t+3*w := by linarith
  have lh : y-3*w≤y+3*w := by linarith
  obtain ⟨K,hK,C⟩ := HL_cut_derivatives
  have jets (s z : ℝ) := finite_HL_cap_test_jets (F t y) t y q m ρ s z
  have cut (s z : ℝ) := C hw t y s z
  obtain ⟨Bt,Bx⟩ := finite_HL_cut_boundary t y w hw
  apply finite_HL_true_mean_current φ hφ hL ab lh htime ψ χ ψt ψx χt χx
  · intro s _ z _
    obtain ⟨T,X,_⟩ := jets s z
    obtain ⟨_,_,a,b,_⟩ := cut s z
    exact ⟨T,X,a.differentiableAt.hasDerivAt,b.differentiableAt.hasDerivAt⟩
  · exact fun z _ => Bt z
  · exact fun s _ => Bx s
  · have cF := finite_HL_joint_height φ hφ hL hM hE htime cap
    have cp : Continuous (Function.uncurry ψ) := by
      change Continuous (fun v : ℝ × ℝ => F t y+q*(v.1-t)+m*(v.2-y)-((v.1-t)^2+(v.2-y)^2)/ρ)
      fun_prop
    have ct : Continuous (fun v : ℝ × ℝ => (v.1-t)/w) := by fun_prop
    have cx : Continuous (fun v : ℝ × ℝ => (v.2-y)/w) := by fun_prop
    have b₀ := hLUnitBump.continuous
    have b₁ := (show ContDiff ℝ 2 (hLUnitBump : ℝ → ℝ) from hLUnitBump.contDiff).continuous_deriv (by simp)
    have Cχ : Continuous (Function.uncurry χ) := (b₀.comp ct).mul (b₀.comp cx)
    have T : Continuous (Function.uncurry χt) := by
      convert (((b₁.comp ct).div_const w).mul (b₀.comp cx)) using 1
      ext v
      exact (cut v.1 v.2).2.2.1.deriv
    have X : Continuous (Function.uncurry χx) := by
      convert ((b₀.comp ct).mul ((b₁.comp cx).div_const w)) using 1
      ext v
      exact (cut v.1 v.2).2.2.2.1.deriv
    have qt : Continuous (Function.uncurry ψt) := by change Continuous (fun v : ℝ × ℝ => q-2*(v.1-t)/ρ); fun_prop
    have mx : Continuous (Function.uncurry ψx) := by change Continuous (fun v : ℝ × ℝ => m-2*(v.2-y)/ρ); fun_prop
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [cp.continuousOn,Cχ.continuousOn,qt.continuousOn,mx.continuousOn,T.continuousOn,X.continuousOn,cF]
end KS.Stability

