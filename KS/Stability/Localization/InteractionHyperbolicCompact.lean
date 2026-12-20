import KS.Stability.Localization.InteractionHyperbolicInterior
import KS.Stability.Localization.InteractionInteriorCollar
import KS.Stability.Localization.InteractionSignedShift
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Uniform real-collar estimates on every fixed family of unit
receiver intervals, including both directions of space translation.
The history never extends beyond its old terminal time. -/
theorem local_interaction_hyperbolic_compact :
    ∃ C M : ℝ,1≤C ∧ 1≤M ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch x₀ ρ a b B A R : ℝ),
    a≤b → b-a≤1 → 1≤B → 1≤A → 0≤R → Real.exp (R+1)≤B → ρ^2*(2*B)^(3/4:ℝ)≤1 →
    let T := B^(3/2:ℝ)
    let W := C*B*(1+Real.log (2+A+B))
    let u := physicalKSNormalizedVelocity φ hφ p epoch x₀ ρ
    let j := fun t x => deriv (deriv (u t)) x
    let w := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ (ρ*B^(1/6:ℝ)) (B^(5/6:ℝ))
    (∀ t∈Icc (T*a) (T*b),0<epoch+ρ^4*t) →
    (∀ t∈Icc (T*a) (T*b),∀ z,|z|≤W → (∫ x in z-B..z+B,(u t x)^2)≤1) →
    (∀ t∈Icc (T*a) (T*b),∀ x,|x|≤W → |u t x|≤A ∧ |j t x|≤A) →
    ∀ c : ℝ,|c|≤R →
    (∀ t∈Icc a b,(∫ x in c-1..c+1,(w t x)^2)≤1) ∧
    B^(-(5/2:ℝ))*(∫ t in a..b,∫ x in c-1..c+1,(iteratedDeriv 2 (w t) x)^2)≤M ∧
    (∫ t in a..b,∫ x in c-1..c+1,|w t x|^3)≤M ∧
    ∀ ξ : ℝ,|ξ|≤1/8 → (∫ t in a..b,∫ x in c-1..c+1,(w t (x+ξ)-w t x)^4)≤M*Real.sqrt |ξ| := by
  obtain ⟨C,M,c1,m1,row⟩ := local_interaction_hyperbolic_interior
  refine ⟨2*C,M,by linarith only [c1],m1,?_⟩
  intro φ hφ p epoch x₀ ρ a b B A R ab short b1 a1 rp wide anti T W u j w pos mass cap
  have bp := zero_lt_one.trans_le b1
  have across (c : ℝ) (hc : |c|≤R+1) (x : ℝ) (hx : |x-B*c|≤C*B*(1+Real.log (2+A+B))) : |x|≤W := by
    have H : |B*c|≤(R+1)*B := by
      rw [abs_mul,abs_of_pos bp,mul_comm B]; exact mul_le_mul_of_nonneg_right hc bp.le
    exact local_interaction_interior_collar a1 b1 c1 wide H hx
  have local' (c : ℝ) (hc : |c|≤R+1) := row φ hφ p epoch x₀ ρ a b c B A ab short b1 a1 anti pos
    (fun t ht z hz => mass t ht z (across c hc z hz)) (fun t ht x hx => cap t ht x (across c hc x hx))
  intro c hc
  have hc' : |c|≤R+1 := by linarith only [hc]
  have one := local' c hc'
  have b0 := Real.rpow_pos_of_pos bp (3/2:ℝ)
  have oldTime (t : ℝ) (ht : t∈Icc a b) : T*t∈Icc (T*a) (T*b) :=
    ⟨mul_le_mul_of_nonneg_left ht.1 b0.le,mul_le_mul_of_nonneg_left ht.2 b0.le⟩
  have center : |B*c|≤W := by
    apply across c hc'
    rw [sub_self,abs_zero]
    have lc := Real.log_nonneg (by linarith only [a1,b1] : 1≤2+A+B)
    have nc := zero_le_one.trans c1
    positivity
  obtain ⟨field,jet⟩ := local_hyperbolic_field φ hφ (p:=p) (epoch:=epoch) (x₀:=x₀) (ρ:=ρ) bp
  have jac := (local_hyperbolic_jacobians u w (B:=B) (a:=a) (b:=b) (l:=c-1) (h:=c+1) bp field
    (fun t ht x => jet t (pos _ (oldTime t ht)) x)).1
  have squares (t : ℝ) (ht : t∈Icc a b) : (∫ x in c-1..c+1,(w t x)^2)≤1 := by
    have H := jac t; rw [mul_sub,mul_add,mul_one] at H
    exact H.le.trans (mass _ (oldTime t ht) (B*c) center)
  refine ⟨squares,one.1,one.2.1,?_⟩
  intro ξ xsmall
  apply local_interaction_signed_shift w xsmall
  intro z hz
  have tri := abs_add_le (z-c) c; rw [sub_add_cancel] at tri
  exact (local' z (by linarith only [tri,hz,hc])).2.2
end KS.Stability