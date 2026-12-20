import KS.Stability.PhysicalSpace.ActualMovingLayeredSourcePairing
import KS.Stability.PhysicalSpace.ActualMovingFiniteMaterialCoefficient
import KS.Stability.PhysicalSpace.ActualMovingFiniteRectangleSlots

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- Replace the generator in the actual finite rectangle time
density by its clamped spatial form at the same real time. Both
signed material terms and cutoff sources are retained. -/
theorem IsPhysicalLinearizedHeight.actual_moving_rectangle_spatial_slice
    {n : ℕ} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (hs : 0 < s) (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (t₀ : TimeInterval T)
    (ht₀ : 0 < (t₀ : ℝ)) (htT : (t₀ : ℝ) < T)
    (ε : ℝ) (hε : 0 < ε) (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (cur : PhysicalFiniteHeightLayer φ hφ) (c d : ℝ)
    (ha : 0 < cur.a) (hcd : c < d)
    (htI : ∀ i, (s : ℝ)+(t₀ : ℝ) ∈ Icc
      ((Fin.cons (α := fun _ => PhysicalFiniteHeightLayer φ hφ) cur j i).a)
      ((Fin.cons (α := fun _ => PhysicalFiniteHeightLayer φ hφ) cur j i).b))
    (hBuf : ∀ i x, x ∈ Icc c d →
      let j' := Fin.cons (α := fun _ => PhysicalFiniteHeightLayer φ hφ) cur j i
      x+cur.speed*((s : ℝ)+(t₀ : ℝ)-cur.epoch)-j'.speed*((s : ℝ)+(t₀ : ℝ)-j'.epoch) ∈
        Ioo (j'.u+4*j'.age*(j'.L : ℝ)) (j'.v-4*j'.age*(j'.L : ℝ)))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    (hc : χ c = 0) (hd : χ d = 0) (hc₁ : deriv χ c = 0) (hd₁ : deriv χ d = 0) :
    let t := (s : ℝ)+(t₀ : ℝ)
    let p := cur.speed
    let s₀ := cur.epoch
    let ρ := physicalLinearizedHeightMollifier ε hε
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) t
    let Vₚ := fun x => V (x+p*(t-s₀))
    let W := fun x => χ x*Vₚ x
    let j' := Fin.cons (α := fun _ => PhysicalFiniteHeightLayer φ hφ) cur j
    let B := fun x => ∑ i,(j' i).observe p s₀ x t
    let Y := fun x => Real.exp (-B x)*W x
    let A := deriv B
    let Q := fun x => Real.exp (-B x)*Y x
    let U := physicalKSHeightSlope φ hφ t
    let Uₚ := physicalKSGalileanVelocity φ hφ p s₀ t
    let R := fun x => χ x*centeredLinearizedHeightDriftError ρ U
        (fun y => ((h1D1 (P t₀)) y).re) (x+p*(t-s₀))+linearizedHeightCutoffSource χ Vₚ Uₚ x
    (∫ x in c..d,actualMovingFiniteRectangleDensity φ hφ s T P₀ P ρ χ j cur (t,x)) =
      (∫ x in c..d,-((deriv (deriv Y) x+A x^2*Y x)^2)+
        (2*A x*deriv Y x+deriv A x*Y x)^2+deriv Y x^2-(A x*Y x)^2)+
      (∫ x in c..d,(deriv Uₚ x/2-Uₚ x*A x)*(Y x)^2)+(∫ x in c..d,R x*Q x)+
      (∫ x in c..d,actualMovingFiniteRectangleMaterial φ hφ j cur (t,x)*(Y x)^2) := by
  let t := (s : ℝ)+(t₀ : ℝ)
  let p := cur.speed
  let s₀ := cur.epoch
  let ρ := physicalLinearizedHeightMollifier ε hε
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) t
  let Vₚ := fun x => V (x+p*(t-s₀))
  let W := fun x => χ x*Vₚ x
  let j' := Fin.cons (α := fun _ => PhysicalFiniteHeightLayer φ hφ) cur j
  let B := fun x => ∑ i,(j' i).observe p s₀ x t
  let E := fun x => Real.exp (-B x)
  let Y := fun x => E x*W x
  let Q := fun x => E x*Y x
  let F := fun x => actualMovingFiniteRectangleDensity φ hφ s T P₀ P ρ χ j cur (t,x)
  let J := fun x => χ x*((linearizedHeightWeakRHS φ hφ s T P
    (centeredLinearizedHeightKernel ρ (x+p*(t-s₀))) (t-s)).re+p*deriv V (x+p*(t-s₀)))
  let M := actualMovingFiniteRectangleMaterial φ hφ j cur
  obtain ⟨hρ,_,_,_,_⟩ := physicalLinearizedHeightMollifier_spec ε hε
  have htI₀ : t ∈ Icc cur.a cur.b := by simpa only [Fin.cons_zero] using htI 0
  have hBuf₀ : Icc c d ⊆ Icc (cur.u+4*cur.age*(cur.L : ℝ)) (cur.v-4*cur.age*(cur.L : ℝ)) := by
    intro x hx
    have H := hBuf 0 x hx
    simp only [Fin.cons_zero,add_sub_cancel_right] at H
    exact ⟨H.1.le,H.2.le⟩
  have hMb := actualMovingFiniteRectangleMaterial_bounded_on_rect φ hφ j cur c d ha hBuf₀
  have hVr := hP.regularizedValue_contDiff_four φ hφ s T P₀ P ρ hρ t₀
  have hW : Continuous W := hχ.continuous.mul (hVr.continuous.comp (continuous_id.add continuous_const))
  have hB : Continuous B := by
    let B₂ := fun z : ℝ × ℝ => ∑ i,(j' i).observe p s₀ z.2 z.1
    let C := fun x : ℝ => (t,x)
    have hB₂ : Continuous B₂ := continuous_finsetSum _ (fun i _ => (j' i).observe_joint_continuous p s₀)
    have hC : Continuous C := continuous_const.prodMk continuous_id
    change Continuous (B₂ ∘ C)
    exact hB₂.comp hC
  have hE : Continuous E := Real.continuous_exp.comp hB.neg
  have hY : Continuous Y := hE.mul hW
  have hQ : Continuous Q := hE.mul hY
  have hBox : IsCompact (Icc cur.a cur.b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  have hY₂ := BoundedMeasurableOnRect.continuousOn hBox ((hY.comp continuous_snd).pow 2)
  have hMI : IntervalIntegrable (fun x => M (t,x)*(Y x)^2) volume c d :=
    (hMb.mul hY₂).intervalIntegrable_slice hcd.le (fun _ hx => ⟨htI₀,hx⟩)
  have htStart : (s : ℝ) < t := by dsimp [t]; linarith only [ht₀]
  have htEnd : t ≤ (s : ℝ)+(T : ℝ) := by dsimp [t]; linarith only [htT]
  have hKernel := (hP.actual_moving_mollifier_kernel_fields φ hφ s T hs P₀ P
    ε hε χ hχ.continuous p s₀ t t c d le_rfl htStart htEnd).2
  have hPath : Continuous (fun x : ℝ => (t,x)) := continuous_const.prodMk continuous_id
  have hPath' : MapsTo (fun x : ℝ => (t,x)) (Icc c d) (Icc t t ×ˢ Icc c d) :=
    fun x hx => ⟨⟨le_rfl,le_rfl⟩,hx⟩
  have hJ : ContinuousOn J (Icc c d) := hKernel.comp hPath.continuousOn hPath'
  have hJI : IntervalIntegrable (fun x => J x*Q x) volume c d :=
    (hJ.mul hQ.continuousOn).intervalIntegrable_of_Icc hcd.le
  have hSp := hP.actual_moving_layered_source_pairing φ hφ s T hs P₀ P t₀ ht₀ htT ε hε
    j' p s₀ c d hcd htI hBuf χ hχ hc hd hc₁ hd₁
  calc
    (∫ x in c..d,F x) = ∫ x in c..d,J x*Q x+M (t,x)*(Y x)^2 := by
      apply intervalIntegral.integral_congr
      intro x _
      exact actualMovingFiniteRectangleDensity_eq_source_add_material φ hφ s T P₀ P ρ χ j cur t x
    _ = (∫ x in c..d,J x*Q x)+(∫ x in c..d,M (t,x)*(Y x)^2) :=
      intervalIntegral.integral_add hJI hMI
    _ = _ := congrArg (fun z : ℝ => z+(∫ x in c..d,M (t,x)*(Y x)^2)) hSp


end KS.Stability
