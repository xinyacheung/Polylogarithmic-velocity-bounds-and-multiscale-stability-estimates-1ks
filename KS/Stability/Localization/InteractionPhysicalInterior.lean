import KS.Stability.Localization.InteractionPhysicalShell
import KS.Stability.Localization.InteractionShellCenter
import KS.Stability.Localization.InteractionOuterSeed
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Uniform fixed-orbit interior payoff after n spatial layers. Only
the old pointwise cap, old radius-B masses and the true PDE enter. -/
theorem local_interaction_physical_interior :
    ∃ α P : ℝ,0<α ∧ 1≤P ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch x₀ r a b c B A : ℝ) (n : ℕ),
    a≤b → 1≤B → b-a≤B^(3/2:ℝ) → r^2*(2*B)^(3/4:ℝ)≤1 → 0≤A →
    (∀ t∈Icc a b,0<epoch+r^4*t) →
    let u := physicalKSNormalizedVelocity φ hφ p epoch x₀ r
    let j := fun t x => deriv (deriv (u t)) x
    let d := fun z => ∫ t in a..b,∫ x in z-B..z+B,(j t x)^2
    let k := fun z => B⁻¹*(∫ t in a..b,∫ x in z-B..z+B,|u t x|^3)
    (∀ t∈Icc a b,∀ z,|z-c|≤n*(11*B) → (∫ x in z-B..z+B,(u t x)^2)≤1) →
    (∀ t∈Icc a b,∀ x,|x-c|≤n*(11*B)+B → |u t x|≤A ∧ |j t x|≤A) →
    k c+α*d c≤2*P+(B⁻¹*((b-a)*A)+α*((b-a)*(2*B*A^2)))/(2:ℝ)^n := by
  obtain ⟨α,P,ap,p1,shell⟩ := local_interaction_physical_shell
  refine ⟨α,P,ap,p1,?_⟩
  intro φ hφ p epoch x₀ r a b c B A n ab hb hist anti aa pos u j d k mass cap
  have bp := zero_lt_one.trans_le hb
  have scale : finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r 1=u := by
    funext t x; simp only [u,finiteProtectedHLSlowVelocity,one_mul]
  have jets (i : ℕ) (hi : i≤4) (l h : ℝ) : ContinuousOn (fun z : ℝ×ℝ => iteratedDeriv i (u z.1) z.2) (Icc a b ×ˢ Icc l h) := by
    have H := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (L:=1) (r:=r) (l:=l) (h:=h)
      (fun t ht => by simpa only [one_mul] using pos t ht) i hi
    simpa only [scale] using H
  have tri (x y : ℝ) : |x-c|≤|x-y|+|y-c| := by
    simpa only [show x-y+(y-c)=x-c by ring] using abs_add_le (x-y) (y-c)
  have time := sub_nonneg.mpr ab
  let F := fun z => k z+α*d z
  apply local_interaction_shell_center F (c:=c) (s:=11*B) (by positivity) (by positivity) (zero_le_one.trans p1) n
  · intro z hz
    have cu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc (z-B) (z+B)) := by
      simpa only [iteratedDeriv_zero,Function.uncurry_def] using jets 0 (by decide) (z-B) (z+B)
    have cj : ContinuousOn (Function.uncurry j) (Icc a b ×ˢ Icc (z-B) (z+B)) := by
      simpa only [j,Function.uncurry_def,show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero] using jets 2 (by decide) (z-B) (z+B)
    have lift (x : ℝ) (hx : x∈Icc (z-B) (z+B)) : |x-c|≤n*(11*B)+B := by
      have side : |x-z|≤B := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
      linarith only [tri x z,side,hz]
    obtain ⟨D,K⟩ := local_interaction_outer_seed u j ab bp aa cu cj (fun t ht x hx => cap t ht x (lift x hx))
      (fun t ht => mass t ht z hz)
    exact add_le_add K (mul_le_mul_of_nonneg_left D ap.le)
  · intro z hz H hp prior
    exact shell φ hφ p epoch x₀ r a b z B H ab hb hist anti hp pos
      (fun t ht x hx => mass t ht x (by linarith only [tri x z,hx,hz])) prior
end KS.Stability