import KS.Stability.DeepWings.ActualMinimizedResidualPayment
import KS.Stability.DeepWings.ActualFirstGradientAbsorption

open Set MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- At the same true minimizing phase, do not charge the first
physical derivative at its raw large-amplitude scale. Reserve
κ-ε of the original shape curvature for the gated interval. -/
theorem actual_deep_wing_minimized_shape_reserved_curvature {ι : Type*} (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {a b c d t : ℝ} (ap : 0<a)
    (cd : c≤d) (ht : t∈Ioo a b)
    (ψ : ℝ → ℝ) (ψc : ContDiff ℝ 4 ψ)
    (ζ : ℝ → ℝ → ℝ) (ζfix : ζ t=ψ*ψ)
    (S : ι → ℝ → ℝ → ℝ) (i : ι) (Sc : ContDiff ℝ 4 (S i t))
    (Bₐ : ℝ → ℝ) (Bac : Continuous Bₐ) (m mₜ aₜ zₜ κ rank ε : ℝ) (ep : 0<ε) (K : ℝ≥0)
    (ends : ∀ x∈({c,d} : Set ℝ),∀ j<4,iteratedDeriv j ψ x=0)

    (dz : ∀ x∈Icc c d,HasDerivAt (fun s => ζ s x) (-zₜ*deriv (ψ*ψ) x) t)
    (ds : ∀ x∈Icc c d,HasDerivAt (fun s => S i s x) (mₜ+aₜ*Bₐ x) t) :
    let U := physicalKSHeightSlope φ hφ
    let V := fun x => U t x-S i t x
    let W := ψ*V
    let F := fun τ x => ζ τ x*(U τ x-S i τ x)^2/2
    let G := fun x => (-zₜ*deriv (ψ*ψ) x)*(V x)^2/2+ζ t x*V x*
      (-iteratedDeriv 4 (U t) x-iteratedDeriv 2 (U t) x-U t x*deriv (U t) x-(mₜ+aₜ*Bₐ x))
    let E := fun τ => sInf (range (fun q => ∫ x in c..d,ζ τ x*(U τ x-S q τ x)^2/2))
    let cut := fun x => 6*(deriv ψ x)^2*(deriv V x)^2-
      ((deriv ψ x)^2+4*deriv ψ x*iteratedDeriv 3 ψ x+3*(iteratedDeriv 2 ψ x)^2)*(V x)^2
    let shell := fun x => deriv (ψ*ψ) x*(V x)^2*((S i t x-zₜ)/2+V x/3)-(ψ*ψ) x*V x*(mₜ+aₜ*Bₐ x)
      +(ψ*ψ) x*V x*(-iteratedDeriv 4 (S i t) x-iteratedDeriv 2 (S i t) x-(S i t x-m)*deriv (S i t) x)
    ContinuousOn (Function.uncurry F) (Ioo a b ×ˢ Icc c d) →
    ContinuousOn G (Icc c d) →
    (∀ x∈Icc c d,LipschitzOnWith K (fun τ => F τ x) (Ioo a b)) →
    (∀ τ∈Ioo a b,BddBelow (range (fun q => ∫ x in c..d,ζ τ x*(U τ x-S q τ x)^2/2))) →
    E t=(∫ x in c..d,F t x) →
    (∫ x in c..d,(ψ*ψ) x*V x*deriv (S i t) x)=0 →
    κ*(∫ x in c..d,(iteratedDeriv 2 W x)^2)≤
      (∫ x in c..d,(iteratedDeriv 2 W x)^2+deriv (S i t) x*(W x)^2/2)+rank →
    ∀ D,HasDerivAt E D t →
    D+(κ-ε)*(∫ x in c..d,(iteratedDeriv 2 W x)^2)≤
      rank+(4*ε)⁻¹*(∫ x in c..d,(W x)^2)+(∫ x in c..d,cut x+shell x) := by
  intro U V W F G E cut shell cF cG lip below touch phase spectral D dE
  have P := actual_deep_wing_minimized_residual_payment φ hφ ap cd ht ψ ψc ζ ζfix S i Sc
    Bₐ Bac m mₜ aₜ zₜ κ rank K ends dz ds cF cG lip below touch phase spectral D dE
  have tp := ap.trans ht.1
  have ψl : ψ c=0 := by simpa only [iteratedDeriv_zero] using ends c (by simp) 0 (by decide)
  have ψr : ψ d=0 := by simpa only [iteratedDeriv_zero] using ends d (by simp) 0 (by decide)
  have anti := actual_deep_wing_first_gradient_absorption φ hφ tp cd ep ψ (S i t)
    (ψc.of_le (by decide)) (Sc.of_le (by decide)) ψl ψr
  change (∫ x in c..d,(deriv W x)^2)≤ε*(∫ x in c..d,(iteratedDeriv 2 W x)^2)+
    (4*ε)⁻¹*(∫ x in c..d,(W x)^2) at anti
  have Uc : ContDiff ℝ 4 (U t) := physicalKSHeightSlope_space_contDiff_four φ hφ tp
  have Vc := Uc.sub Sc
  have dc : Continuous (deriv W) := (ψc.mul Vc).continuous_deriv (by decide)
  have δ₁ := ψc.continuous_deriv (by decide)
  have δ₂ := ψc.continuous_iteratedDeriv 2 (by decide)
  have δ₃ := ψc.continuous_iteratedDeriv 3 (by decide)
  have dv := Vc.continuous_deriv (by decide)
  have sv := Vc.continuous
  have s₁ := Sc.continuous_deriv (by decide)
  have s₂ := Sc.continuous_iteratedDeriv 2 (by decide)
  have s₄ := Sc.continuous_iteratedDeriv 4 (by decide)
  have w₁ := (ψc.mul ψc).continuous_deriv (by decide)
  have k₁ : Continuous cut := by
    dsimp only [cut]
    fun_prop
  have k₂ : Continuous shell := by
    dsimp only [shell]
    fun_prop
  change D+κ*(∫ x in c..d,(iteratedDeriv 2 W x)^2)≤
    rank+(∫ x in c..d,(deriv W x)^2+cut x+shell x) at P
  simp_rw [add_assoc ((deriv W _)^2)] at P
  rw [intervalIntegral.integral_add (μ:=volume) (f:=fun x=>(deriv W x)^2)
    (g:=fun x=>cut x+shell x) ((dc.pow 2).intervalIntegrable c d) ((k₁.add k₂).intervalIntegrable c d)] at P
  linarith only [P,anti]

end KS.Stability