import KS.Stability.PhysicalSpace.ActualMovingLayeredSpatialTrace
import KS.Stability.PhysicalSpace.ActualMovingSourceSlice
import KS.Stability.PhysicalSpace.ActualMovingMollifierKernelFields
import KS.Stability.Estimates.MovingActualGeometricCoefficient
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

private theorem interval_pairing_of_source_sum {c d : ℝ} (hcd : c ≤ d)
    {J L S R Q : ℝ → ℝ} (hJ : ContinuousOn J (Icc c d))
    (hL : Continuous L) (hS : Continuous S) (hQ : Continuous Q)
    (he : ∀ x, J x=L x+S x+R x) :
    (∫ x in c..d,J x*Q x) =
      (∫ x in c..d,L x*Q x)+(∫ x in c..d,S x*Q x)+(∫ x in c..d,R x*Q x) := by
  have hR : ContinuousOn R (Icc c d) := by
    apply ((hJ.sub hL.continuousOn).sub hS.continuousOn).congr
    intro x _
    change R x = J x-L x-S x
    rw [he x]
    ring
  have hLI : IntervalIntegrable (fun x => L x*Q x) volume c d :=
    (hL.mul hQ).intervalIntegrable c d
  have hSI : IntervalIntegrable (fun x => S x*Q x) volume c d :=
    (hS.mul hQ).intervalIntegrable c d
  have hRI : IntervalIntegrable (fun x => R x*Q x) volume c d :=
    (hR.mul hQ.continuousOn).intervalIntegrable_of_Icc hcd
  calc
    _ = ∫ x in c..d,(L x*Q x+S x*Q x)+R x*Q x := by
      apply intervalIntegral.integral_congr
      intro x _
      change J x*Q x=L x*Q x+S x*Q x+R x*Q x
      rw [he x]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hLI.add hSI) hRI,intervalIntegral.integral_add hLI hSI]

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
/-- Pair the actual signed time trace's source against its spatial
weight on the real clamped receiving slice. This uses the same moving
mollifier and retains the two genuine errors. -/
theorem IsPhysicalLinearizedHeight.actual_moving_layered_source_pairing
    {n : ℕ} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (hs : 0 < s) (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (t₀ : TimeInterval T)
    (ht₀ : 0 < (t₀ : ℝ)) (htT : (t₀ : ℝ) < T)
    (ε : ℝ) (hε : 0 < ε)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ c d : ℝ)
    (hcd : c < d) (htI : ∀ i, (s : ℝ)+(t₀ : ℝ) ∈ Icc (j i).a (j i).b)
    (hBuf : ∀ i x, x ∈ Icc c d →
      x+p*((s : ℝ)+(t₀ : ℝ)-s₀)-(j i).speed*((s : ℝ)+(t₀ : ℝ)-(j i).epoch) ∈
        Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ)))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    (hc : χ c = 0) (hd : χ d = 0) (hc₁ : deriv χ c = 0) (hd₁ : deriv χ d = 0) :
    let ρ := physicalLinearizedHeightMollifier ε hε
    let t := (s : ℝ)+(t₀ : ℝ)
    let g := p*(t-s₀)
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) t
    let Vₚ := fun x => V (x+g)
    let W := fun x => χ x*Vₚ x
    let B := fun x => ∑ i,(j i).observe p s₀ x t
    let Y := fun x => Real.exp (-B x)*W x
    let A := deriv B
    let U := physicalKSHeightSlope φ hφ t
    let Uₚ := physicalKSGalileanVelocity φ hφ p s₀ t
    let Q := fun x => Real.exp (-B x)*Y x
    let J := fun x => χ x*((linearizedHeightWeakRHS φ hφ s T P
      (centeredLinearizedHeightKernel ρ (x+g)) (t-s)).re+p*deriv V (x+g))
    let R := fun x => χ x*centeredLinearizedHeightDriftError ρ U
        (fun y => ((h1D1 (P t₀)) y).re) (x+g)+linearizedHeightCutoffSource χ Vₚ Uₚ x
    (∫ x in c..d,J x*Q x) =
      (∫ x in c..d,-((deriv (deriv Y) x+A x^2*Y x)^2)+
        (2*A x*deriv Y x+deriv A x*Y x)^2+deriv Y x^2-(A x*Y x)^2)+
      (∫ x in c..d,(deriv Uₚ x/2-Uₚ x*A x)*(Y x)^2)+(∫ x in c..d,R x*Q x) := by
  let ρ := physicalLinearizedHeightMollifier ε hε
  obtain ⟨hρ,hρR,_,_,_⟩ := physicalLinearizedHeightMollifier_spec ε hε
  let t := (s : ℝ)+(t₀ : ℝ)
  let g := p*(t-s₀)
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) t
  let Vₚ := fun x => V (x+g)
  let W := fun x => χ x*Vₚ x
  let B := fun x => ∑ i,(j i).observe p s₀ x t
  let Y := fun x => Real.exp (-B x)*W x
  let A := deriv B
  let U := physicalKSHeightSlope φ hφ t
  let Uₚ := physicalKSGalileanVelocity φ hφ p s₀ t
  let Q := fun x => Real.exp (-B x)*Y x
  let J := fun x => χ x*((linearizedHeightWeakRHS φ hφ s T P
    (centeredLinearizedHeightKernel ρ (x+g)) (t-s)).re+p*deriv V (x+g))
  let R := fun x => χ x*centeredLinearizedHeightDriftError ρ U
      (fun y => ((h1D1 (P t₀)) y).re) (x+g)+linearizedHeightCutoffSource χ Vₚ Uₚ x
  have ht : 0 < t := by dsimp [t]; exact add_pos_of_pos_of_nonneg hs t₀.property.1
  have ht' : t ∈ Ioo (s : ℝ) ((s : ℝ)+(T : ℝ)) :=
    ⟨by linarith only [ht₀],by linarith only [htT]⟩
  have he (x : ℝ) : J x = -iteratedDeriv 4 W x-iteratedDeriv 2 W x-Uₚ x*deriv W x+R x :=
    hP.actual_moving_regularized_source_slice φ hφ s T hs P₀ P t₀ ht₀ htT ρ hρ hρR χ hχ p s₀ x
  have hV : ContDiff ℝ 4 V := hP.regularizedValue_contDiff_four φ hφ s T P₀ P ρ hρ t₀
  have hW : ContDiff ℝ 4 W := hχ.mul (hV.comp (contDiff_id.add contDiff_const))
  have hB : Continuous B := by
    let B₂ := fun z : ℝ × ℝ => ∑ i,(j i).observe p s₀ z.2 z.1
    let C := fun x : ℝ => (t,x)
    have hB₂ : Continuous B₂ := continuous_finsetSum _ (fun i _ => (j i).observe_joint_continuous p s₀)
    have hC : Continuous C := continuous_const.prodMk continuous_id
    change Continuous (B₂ ∘ C)
    exact hB₂.comp hC
  have hE : Continuous (fun x => Real.exp (-B x)) := Real.continuous_exp.comp hB.neg
  have hQ : Continuous Q := hE.mul (hE.mul hW.continuous)
  have hUC : Continuous U := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous
  have hUₚ : Continuous Uₚ :=
    (hUC.comp (continuous_id.add continuous_const)).sub continuous_const
  have hKernel := (hP.actual_moving_mollifier_kernel_fields φ hφ s T hs P₀ P
    ε hε χ hχ.continuous p s₀ t t c d le_rfl ht'.1 ht'.2.le).2
  have hPath : Continuous (fun x : ℝ => (t,x)) := continuous_const.prodMk continuous_id
  have hPath' : MapsTo (fun x : ℝ => (t,x)) (Icc c d) (Icc t t ×ˢ Icc c d) :=
    fun x hx => ⟨⟨le_rfl,le_rfl⟩,hx⟩
  have hJC : ContinuousOn J (Icc c d) := by
    let F := fun z : ℝ × ℝ => χ z.2*((linearizedHeightWeakRHS φ hφ s T P
      (centeredLinearizedHeightKernel ρ (z.2+p*(z.1-s₀))) (z.1-s)).re+
        p*deriv (linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) z.1)
          (z.2+p*(z.1-s₀)))
    change ContinuousOn (F ∘ fun x : ℝ => (t,x)) (Icc c d)
    have hF : ContinuousOn F (Icc t t ×ˢ Icc c d) := hKernel
    exact hF.comp hPath.continuousOn hPath'
  let L := fun x => -iteratedDeriv 4 W x-iteratedDeriv 2 W x
  let S := fun x => -Uₚ x*deriv W x
  have hL : Continuous L := (hW.continuous_iteratedDeriv 4 (by norm_num)).neg.sub
    (hW.continuous_iteratedDeriv 2 (by norm_num))
  have hSW : Continuous (deriv W) := by simpa only [iteratedDeriv_one] using hW.continuous_iteratedDeriv 1 (by norm_num)
  have hS : Continuous S := hUₚ.neg.mul hSW
  obtain ⟨hLP,hSP⟩ := hP.actual_moving_layered_spatial_form φ hφ s T P₀ P t₀ ht ρ hρ
    j p s₀ c d hcd htI hBuf χ hχ hc hd hc₁ hd₁
  have hMain := interval_pairing_of_source_sum hcd.le hJC hL hS hQ
    (J := J) (L := L) (S := S) (R := R) (Q := Q) (fun x => by
      rw [he x]
      dsimp only [L,S]
      ring)
  have hLP' : (∫ x in c..d, L x*Q x) =
      ∫ x in c..d,-((deriv (deriv Y) x+A x^2*Y x)^2)+
        (2*A x*deriv Y x+deriv A x*Y x)^2+deriv Y x^2-(A x*Y x)^2 := by
    calc
      _ = ∫ x in c..d,(-deriv (deriv (deriv (deriv W))) x-deriv (deriv W) x)*Q x := by
        simp only [L,iteratedDeriv_succ',iteratedDeriv_zero]
      _ = _ := hLP
  have hSP' : (∫ x in c..d,S x*Q x) =
      ∫ x in c..d,(deriv Uₚ x/2-Uₚ x*A x)*(Y x)^2 := hSP
  exact hMain.trans (congrArg (fun y : ℝ => y+(∫ x in c..d,R x*Q x))
    (congrArg₂ (·+·) hLP' hSP'))


end KS.Stability
