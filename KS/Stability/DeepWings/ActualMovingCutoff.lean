import KS.Stability.Estimates.GapRectangleFields
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- A Lipschitz marker carries one actual translating test. Its time
derivative has the pointwise transport bound on a common full
physical time set, simultaneously for every spatial receiver. -/
theorem actual_deep_wing_moving_cutoff {a b c d : ℝ} (_ab : a≤b) (η z : ℝ → ℝ)
    (smooth : ContDiff ℝ 1 η) (K J : ℝ≥0)
    (ηL : LipschitzWith J η) (zL : LipschitzWith K z) :
    let ζ := fun w : ℝ × ℝ => η (w.2-z w.1)
    let Zt := fun w : ℝ × ℝ => deriv (fun t => ζ (t,w.2)) w.1
    let Zx := fun w : ℝ × ℝ => deriv (fun x => ζ (w.1,x)) w.2
    let box := Icc a b ×ˢ Icc c d
    Continuous ζ ∧
      (∀ x,AbsolutelyContinuousOnInterval (fun t => ζ (t,x)) a b) ∧
      BoundedMeasurableOnRect box Zt ∧ BoundedMeasurableOnRect box Zx ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b),∀ x,
        Zt (t,x)= -(deriv z t)*Zx (t,x) ∧ |Zt (t,x)|≤(K:ℝ)*|Zx (t,x)| := by
  intro ζ Zt Zx box
  have B : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have ζC : Continuous ζ := smooth.continuous.comp (continuous_snd.sub (zL.continuous.comp continuous_fst))
  have C' : Continuous (deriv η) := smooth.continuous_deriv (by norm_num)
  have Zxe (t x : ℝ) : Zx (t,x)=deriv η (x-z t) := deriv_comp_add_const η (-z t) x
  have Zxc : Continuous Zx := (C'.comp (continuous_snd.sub (zL.continuous.comp continuous_fst))).congr
    (by rintro ⟨t,x⟩; exact (Zxe t x).symm)
  have TL (x : ℝ) : LipschitzWith (J*K) (fun t => ζ (t,x)) := by
    have H : LipschitzWith K (fun t => x-z t) := by
      apply LipschitzWith.of_dist_le_mul
      intro t r
      have B := zL.dist_le_mul r t
      simp only [Real.dist_eq] at B ⊢
      rwa [show x-z t-(x-z r)=z r-z t by ring,abs_sub_comm t r]
    exact ηL.comp H
  have Ztm : Measurable Zt := by
    let E := fun x t : ℝ => ζ (t,x)
    have hC : Continuous (Function.uncurry E) := ζC.comp continuous_swap
    have R := (measurable_deriv_with_param (f:=E) hC).comp measurable_swap
    exact R
  have bt : BoundedMeasurableOnRect box Zt := by
    refine ⟨Zt,Ztm,fun _ _ => rfl,(J:ℝ)*K,by positivity,?_⟩
    rintro ⟨t,x⟩ _
    have H := norm_deriv_le_of_lipschitz (x₀:=t) (TL x)
    simpa only [Real.norm_eq_abs,NNReal.coe_mul] using H
  have D : ∀ᵐ t ∂volume.restrict (Ioc a b),DifferentiableAt ℝ z t := by
    have L : LipschitzOnWith K z (univ : Set ℝ) := zL.lipschitzOnWith
    have ae := L.ae_differentiableWithinAt_of_mem_real
    exact ae_restrict_of_ae (ae.mono fun t ht => (ht (mem_univ t)).differentiableAt univ_mem)
  refine ⟨ζC,fun x => (TL x).lipschitzOnWith.absolutelyContinuousOnInterval,bt,
    BoundedMeasurableOnRect.continuousOn B Zxc,?_⟩
  filter_upwards [D] with t ht
  intro x
  have E := ((smooth.differentiable (by norm_num) (x-z t)).hasDerivAt).comp t
    (ht.hasDerivAt.const_sub x)
  have eq : Zt (t,x)= -(deriv z t)*Zx (t,x) := by
    rw [Zxe t x]
    change deriv (fun τ => η (x-z τ)) t=_
    rw [show (fun τ => η (x-z τ))=η ∘ (fun τ => x-z τ) from rfl,E.deriv]
    ring
  refine ⟨eq,?_⟩
  rw [eq,abs_mul,abs_neg]
  have Kd := norm_deriv_le_of_lipschitz (x₀:=t) zL
  rw [Real.norm_eq_abs] at Kd
  exact mul_le_mul_of_nonneg_right Kd (abs_nonneg _)

end KS.Stability
