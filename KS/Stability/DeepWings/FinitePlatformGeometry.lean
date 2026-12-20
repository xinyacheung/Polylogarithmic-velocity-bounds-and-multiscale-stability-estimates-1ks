import KS.Stability.DeepWings.FiniteFootSpan
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology
namespace KS.Stability

/-- A common physical platform at the two true feet pays the wing
geometry quadratically in its own local amplitude. The global layer
amplitude is used only to justify the fixed foot-shell buffer. -/
theorem PhysicalFiniteHeightLayer.wing_platform_geometry {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {t x m S : ℝ} (ap : 0<j.a)
    (ht : t∈Icc j.a j.b) (Lp : 0<j.L)
    (buffer : ∀ y,|y-x|≤4*j.age*(j.L:ℝ) →
      y∈Icc (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ))) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
    let l := x-gapRayLength f (-1) (t,x)
    let r := x+gapRayLength f 1 (t,x)
    |U t l-m|≤S → |U t r-m|≤S →
      finiteClippedEnvelopeGeometry H j.hab j.huv j.age (t,x)≤S^2/2 := by
  intro H U f l r hl hr
  have ⟨len,span,_,_⟩ := j.wing_actual_foot_span ap ht Lp buffer
  change 0≤r-l at len
  change r-l=j.age*(U t l-U t r) at span
  have p := j.hAge
  have cap : r-l≤2*j.age*S := by
    have B : U t l-U t r≤2*S := by linarith only [(abs_le.mp hl).2,(abs_le.mp hr).1]
    rw [span,show 2*j.age*S=j.age*(2*S) by ring]
    exact mul_le_mul_of_nonneg_left B p.le
  have sq := pow_le_pow_left₀ len cap 2
  have form : finiteClippedEnvelopeGeometry H j.hab j.huv j.age (t,x)=
      (x-l)*(r-x)/(2*j.age^2) := by
    dsimp only [finiteClippedEnvelopeGeometry,l,r,f]
    ring
  rw [form]
  apply (div_le_iff₀ (by positivity : 0<2*j.age^2)).mpr
  nlinarith only [sq,sq_nonneg ((x-l)-(r-x))]

end KS.Stability
