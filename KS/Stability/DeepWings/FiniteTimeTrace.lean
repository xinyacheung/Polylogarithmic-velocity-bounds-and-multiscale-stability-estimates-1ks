import KS.Stability.DeepWings.FiniteMaterialSign
import KS.Stability.FiniteIntervals.ObserverLipschitzTime
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology
namespace KS.Stability

/-- Finite physical wing material law tested in time with both true
traces. Test time regularity is only absolute continuity, as needed
for a cutoff transported by a Lipschitz marker. -/
theorem PhysicalFiniteHeightLayer.wing_time_trace {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {a b c d : ℝ} (ap : 0<j.a) (Lp : 0<j.L)
    (ab : a≤b) (lo : j.a<a) (hi : b<j.b)
    (inner : Ioo c d⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (buffer : ∀ x∈Ioo c d,∀ y,|y-x|≤4*j.age*(j.L:ℝ) →
      y∈Icc (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (K : ℝ) (slope : ∀ t∈Ioo j.a j.b,∀ x∈Ioo j.u j.v,∀ y∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t x-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t y|≤K*|x-y|) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let e := fun t x => physicalKSHeightLinearTerm φ hφ t (x+j.speed*(t-j.epoch))
    let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
    let p := fun t => deriv (twoFootEnvelopeIn (H t) j.age j.u j.v)
    let l := fun z : ℝ × ℝ => z.2-gapRayLength f (-1) z
    let r := fun z : ℝ × ℝ => z.2+gapRayLength f 1 z
    let w := fun z : ℝ × ℝ => (z.2-l z)/(r z-l z)
    let e_c := fun z : ℝ × ℝ => (1-w z)*e z.1 (l z)+w z*e z.1 (r z)
    let Dₓ := fun t x => deriv (fun y => f (t,y)) x
    let F := fun t x => e t x-e_c (t,x)+finiteClippedEnvelopeGeometry H j.hab j.huv j.age (t,x)-
      (Dₓ t x)^2/2-p t x*Dₓ t x
    ∀ᵐ x ∂volume,x∈Ioo c d → ∀ ψ : ℝ → ℝ,AbsolutelyContinuousOnInterval ψ a b →
      IntervalIntegrable (fun t => F t x*ψ t) volume a b ∧
        (∫ t in a..b,f (t,x)*deriv ψ t)=
          f (b,x)*ψ b-f (a,x)*ψ a-(∫ t in a..b,F t x*ψ t) := by
  intro H e f p l r w ec Dx F
  have act := j.wing_material_sign ap Lp inner buffer K slope
  have swap := (Measure.measurePreserving_swap (μ:=(volume : Measure ℝ))
    (ν:=(volume : Measure ℝ))).quasiMeasurePreserving.ae act
  filter_upwards [Measure.ae_ae_of_ae_prod swap] with x hx hx'
  intro ψ hψ
  have L := finiteClippedEnvelopeGap_time_lipschitz (x:=x) H j.hab j.huv j.hAge j.timeLip j.spaceLip
  have ac := L.lipschitzOnWith.absolutelyContinuousOnInterval (a:=a) (b:=b)
  have Eq : ∀ᵐ t : ℝ,t∈uIoc a b → deriv (fun s => f (s,x)) t*ψ t=F t x*ψ t := by
    filter_upwards [hx] with t ht ht'
    rw [uIoc_of_le ab] at ht'
    have inside : (t,x)∈Ioo j.a j.b ×ˢ Ioo c d :=
      ⟨⟨lo.trans ht'.1,ht'.2.trans_lt hi⟩,hx'⟩
    have H₀ : deriv (fun s => f (s,x)) t+p t x*Dx t x =
        e t x-ec (t,x)+finiteClippedEnvelopeGeometry H j.hab j.huv j.age (t,x)-(Dx t x)^2/2 :=
      ht inside
    apply congrArg (fun z : ℝ => z*ψ t)
    dsimp only [F]
    linarith only [H₀]
  refine ⟨(ac.intervalIntegrable_deriv.mul_continuousOn hψ.continuousOn).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).2 Eq),?_⟩
  rw [ac.integral_mul_deriv_eq_deriv_mul hψ,intervalIntegral.integral_congr_ae Eq]

end KS.Stability
