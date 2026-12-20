import KS.Stability.Localization.InteractionLogBands
import KS.Stability.Localization.InteractionPositiveShift
import KS.Stability.Localization.InteractionHyperbolicQuarter
import KS.Stability.Localization.HyperbolicJacobian
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Uniform compactness inputs on the true unit receiving cylinder in
Burgers scaling, including all positive fractional translations. -/
theorem local_interaction_hyperbolic_interior :
    ∃ C M : ℝ,1≤C ∧ 1≤M ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch x₀ ρ a b c B A : ℝ),
    a≤b → b-a≤1 → 1≤B → 1≤A → ρ^2*(2*B)^(3/4:ℝ)≤1 →
    let T := B^(3/2:ℝ)
    let W := C*B*(1+Real.log (2+A+B))
    let u := physicalKSNormalizedVelocity φ hφ p epoch x₀ ρ
    let j := fun t x => deriv (deriv (u t)) x
    let w := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ (ρ*B^(1/6:ℝ)) (B^(5/6:ℝ))
    (∀ t∈Icc (T*a) (T*b),0<epoch+ρ^4*t) →
    (∀ t∈Icc (T*a) (T*b),∀ z,|z-B*c|≤W → (∫ x in z-B..z+B,(u t x)^2)≤1) →
    (∀ t∈Icc (T*a) (T*b),∀ x,|x-B*c|≤W → |u t x|≤A ∧ |j t x|≤A) →
    B^(-(5/2:ℝ))*(∫ t in a..b,∫ x in c-1..c+1,(iteratedDeriv 2 (w t) x)^2)≤M ∧
    (∫ t in a..b,∫ x in c-1..c+1,|w t x|^3)≤M ∧
    ∀ ξ : ℝ,0<ξ → ξ≤1/8 → (∫ t in a..b,∫ x in c-1..c+1,(w t (x+ξ)-w t x)^4)≤M*Real.sqrt ξ := by
  obtain ⟨C,M,c1,m1,old⟩ := local_interaction_log_bands
  refine ⟨C,M,c1,m1,?_⟩
  intro φ hφ p epoch x₀ ρ a b c B A ab short b1 a1 anti T W u j w pos mass cap
  have bp := zero_lt_one.trans_le b1
  have tp : 0<T := Real.rpow_pos_of_pos bp _
  have ab' := mul_le_mul_of_nonneg_left ab tp.le
  have hist : T*b-T*a≤B^(3/2:ℝ) := by change _≤T; rw [←mul_sub]; exact (mul_le_mul_of_nonneg_left short tp.le).trans_eq (mul_one T)
  have old' := old φ hφ p epoch x₀ ρ (T*a) (T*b) (B*c) B A ab' b1 a1 hist anti pos mass cap
  obtain ⟨field,jet⟩ := local_hyperbolic_field φ hφ (p:=p) (epoch:=epoch) (x₀:=x₀) (ρ:=ρ) bp
  have jac := local_hyperbolic_jacobians u w (B:=B) (a:=a) (b:=b) (l:=c-1) (h:=c+1) bp field
    (fun t ht x => jet t (pos _ ⟨mul_le_mul_of_nonneg_left ht.1 tp.le,mul_le_mul_of_nonneg_left ht.2 tp.le⟩) x)
  obtain ⟨_,cube,ds⟩ := jac
  simp only [mul_sub,mul_add,mul_one] at ds cube
  refine ⟨?_,cube.le.trans old'.2.1,?_⟩
  · apply (ds ab).le.trans
    have H := old'.1
    change (∫ t in T*a..T*b,∫ x in B*c-B..B*c+B,(deriv (deriv (u t)) x)^2)≤M at H
    simpa only [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero] using H
  · intro ξ xp small
    let J := fun k => (∫ t in T*a..T*b,∫ x in B*c-B..B*c+B,(u t (x+k)-u t x)^4)/Real.sqrt k
    have pk := mul_pos bp xp
    have up : B*ξ≤B/8 := (mul_le_mul_of_nonneg_left small bp.le).trans_eq (by ring)
    have jp : 0≤J (B*ξ) := div_nonneg (intervalIntegral.integral_nonneg ab' (fun _ _ => intervalIntegral.integral_nonneg
      (by linarith only [bp]) (fun x _ => by positivity))) (Real.sqrt_nonneg _)
    have H := local_interaction_positive_shift J pk up jp old'.2.2
    exact local_hyperbolic_quartic u w (a:=a) (b:=b) (l:=c-1) (h:=c+1) bp xp field (by simpa only [mul_sub,mul_add,mul_one] using H)
end KS.Stability