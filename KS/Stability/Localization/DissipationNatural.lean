import KS.Stability.Localization.DissipationPhysical
import KS.Stability.Localization.HyperbolicActualField
import KS.Stability.Localization.HyperbolicJacobian
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Fixed old receiving energy scale. True unweighted dissipation on radius
B/2 is controlled by the outer square mass and B⁻¹ times the actual cubic
integral on radius B. The normalized antidiffusion condition is explicit. -/
theorem local_dissipation_natural :
    ∃ C : ℝ, 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch x₀ ρ B a b M : ℝ), 1≤B → a≤b → b-a≤1 → 0≤M →
      let T := B^(3/2:ℝ)
      let u := physicalKSNormalizedVelocity φ hφ p epoch x₀ ρ
      (∀ t∈Icc a b,0<epoch+ρ^4*(T*t)) →
      (ρ^2*B^(3/4:ℝ))^2≤4 →
      (∀ t∈Icc a b,(∫ y in -B..B,(u (T*t) y)^2)≤M) →
      (∫ t in T*a..T*b,∫ y in -(B/2)..B/2,(iteratedDeriv 2 (u t) y)^2)≤
        C*(M+B⁻¹*(∫ t in T*a..T*b,∫ y in -B..B,|u t y|^3)) := by
  obtain ⟨C,c1,paid⟩ := local_dissipation_physical
  refine ⟨C,c1,?_⟩
  intro φ hφ p epoch x₀ ρ B a b M hB ab short hM T u positive small mass
  have bp := zero_lt_one.trans_le hB
  let r := ρ*B^(1/6:ℝ)
  let L := B^(5/6:ℝ)
  let w := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
  have hL : 1≤L := Real.one_le_rpow hB (by norm_num)
  have lp := zero_lt_one.trans_le hL
  obtain ⟨_,_,time,ν,_,scale⟩ := local_hyperbolic_actual_scale (ρ:=ρ) bp
  change r^4*L=ρ^4*T at time
  change (L^3)⁻¹=B^(-(5/2:ℝ)) at ν
  change (r^2/L)^2/((L^3)⁻¹)=(ρ^2*B^(3/4:ℝ))^2 at scale
  have ht (t : ℝ) (ht : t∈Icc a b) : 0<epoch+r^4*(L*t) := by
    rw [←mul_assoc,time,mul_assoc]; exact positive t ht
  have anti : (r^2/L)^2≤4*(L^3)⁻¹ := (div_le_iff₀ (inv_pos.mpr (pow_pos lp 3))).mp (scale.le.trans small)
  obtain ⟨field,jet⟩ := local_hyperbolic_field φ hφ (p:=p) (epoch:=epoch) (x₀:=x₀) (ρ:=ρ) bp
  have jac (l h : ℝ) := local_hyperbolic_jacobians u w (B:=B) (a:=a) (b:=b) (l:=l) (h:=h) bp field
    (fun t ht y => jet t (positive t ht) y)
  obtain ⟨slice,cubic,_⟩ := jac (-1) 1
  obtain ⟨_,_,dis⟩ := jac (-(1/2)) (1/2)
  simp only [mul_neg_one,mul_one] at slice cubic
  have P := paid φ hφ p epoch x₀ r L a b M hL ab short hM ht anti (fun t ht => (slice t).le.trans (mass t ht))
  have D := dis ab
  change _=∫ t in T*a..T*b,∫ y in B*(-(1/2))..B*(1/2),(iteratedDeriv 2 (u t) y)^2 at D
  rw [show B*(-(1/2))= -(B/2) by ring,show B*(1/2)=B/2 by ring] at D
  rw [ν,D,cubic] at P
  exact P
end KS.Stability