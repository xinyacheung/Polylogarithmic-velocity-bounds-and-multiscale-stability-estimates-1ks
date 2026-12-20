import KS.Stability.Localization.RealCollarContactInputs
import KS.Stability.Localization.HalfReceiverCaps
open Set MeasureTheory SchwartzMap Filter
namespace KS.Stability
/-- In the genuine hyperbolic receiver the parent mass and bending bound
give the single integral budget used by the half-box entropy theorem. -/
theorem local_real_collar_energy_budget (φ : H1) (realφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ ρ B a b M : ℝ) (bp : 0<B) (ab : a≤b) (short : b-a≤1) :
    let r := ρ*B^(1/6:ℝ)
    let L := B^(5/6:ℝ)
    let U := finiteProtectedHLSlowVelocity φ realφ p epoch x₀ r L
    (∀ t∈Icc a b,0<epoch+r^4*(L*t)) →
    (∀ t∈Icc a b,(∫ x in (-1:ℝ)..1,(U t x)^2)≤1) →
    B^(-(5/2):ℝ)*(∫ t in a..b,∫ x in (-1:ℝ)..1,(iteratedDeriv 2 (U t) x)^2)≤M →
    (∫ t in a..b,∫ x in (-1:ℝ)..1,(U t x)^2+(L^3)⁻¹*(iteratedDeriv 2 (U t) x)^2)≤1+M := by
  intro r L U pos mass bending
  have sj : (-1:ℝ)≤1 := by norm_num
  let S := Icc a b ×ˢ Icc (-1:ℝ) 1
  let f := fun t x => (U t x)^2
  let g := fun t x => (iteratedDeriv 2 (U t) x)^2
  have J (i : ℕ) (hi : i≤4) := finite_HL_joint_slow_jet φ realφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) pos i hi
  have cu : ContinuousOn (Function.uncurry U) S := by simpa only [U,Function.uncurry_def,iteratedDeriv_zero] using J 0 (by decide)
  have cf : ContinuousOn (Function.uncurry f) S := (continuous_pow 2).comp_continuousOn cu
  have cg : ContinuousOn (Function.uncurry g) S := (J 2 (by decide)).pow 2
  have tf := local_box_time_integrable ab sj f cf
  have tg := local_box_time_integrable ab sj g cg
  have xf := (finite_HL_rectangle_integrals ab sj f cf).2.2.1
  have xg := (finite_HL_rectangle_integrals ab sj g cg).2.2.1
  let ν := (L^3)⁻¹
  have ident : ν=B^(-(5/2):ℝ) := (local_hyperbolic_actual_scale (ρ:=ρ) bp).2.2.2.1
  have sum : (∫ t in a..b,∫ x in (-1:ℝ)..1,f t x+ν*g t x)=
      (∫ t in a..b,∫ x in (-1:ℝ)..1,f t x)+ν*(∫ t in a..b,∫ x in (-1:ℝ)..1,g t x) := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add tf (tg.const_mul ν)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ab] at ht
    change (∫ x in (-1:ℝ)..1,f t x+ν*g t x)=(∫ x in (-1:ℝ)..1,f t x)+ν*(∫ x in (-1:ℝ)..1,g t x)
    rw [intervalIntegral.integral_add (xf t ht) ((xg t ht).const_mul ν),intervalIntegral.integral_const_mul]
  have F := intervalIntegral.integral_mono_on (μ:=volume) (g:=fun _ => (1:ℝ)) ab tf intervalIntegrable_const mass
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at F
  change (∫ t in a..b,∫ x in (-1:ℝ)..1,f t x+ν*g t x)≤1+M
  rw [sum,ident]
  exact add_le_add (F.trans short) bending
end KS.Stability
