import KS.Stability.Reverse.JointLocalEnvelopeDerivative
import KS.Stability.DeepWings.ActualPhysicalCoarseWingsAllAges

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

private theorem abs_blend_sub_le {A B C S w : ℝ} (hw : w∈Icc (0:ℝ) 1)
    (ac : |A-C|≤S) (bc : |B-C|≤S) :
    |(1-w)*A+w*B-C|≤S := by
  calc
    _ = |(1-w)*(A-C)+w*(B-C)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ = (1-w)*|A-C|+w*|B-C| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hw.2),abs_of_nonneg hw.1]
    _ ≤ (1-w)*S+w*S := add_le_add
      (mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr hw.2)) (mul_le_mul_of_nonneg_left bc hw.1)
    _ = S := by ring

/-- All true foreshadow feet in the widened wing may be compared before
choosing the two receivers. The finite-envelope velocity is the convex
mean of its actual foot velocities, in the same Galilean frame and
with the same finite minimization domain. -/
theorem actual_deep_wing_finite_slope_oscillation_of_lab_feet
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t p epoch a b h L K c d S : ℝ}
    (tp : 0<t) (ab : a≤b) (hp : 0<h) (Lp : 0<L)
    (room : Icc c d⊆Ioo (a+4*h*L) (b-4*h*L)) :
    let H := physicalKSGalileanHeight φ hφ p epoch t
    let U := physicalKSGalileanVelocity φ hφ p epoch t
    let F := twoFootEnvelopeIn H h a b
    let o := p*(t-epoch)
    let G := fun x => physicalKSHeight φ hφ t x-p*x
    (∀ x∈Icc a b,∀ y∈Icc a b, |H x-H y|≤L*|x-y|) →
    (∀ x∈Ioo a b,∀ y∈Ioo a b, |U x-U y|≤K*|x-y|) →
    (∀ X∈Icc (c-h*L+o) (d+h*L+o),∀ Y∈Icc (c-h*L+o) (d+h*L+o),
      ∀ v w : ℝ,v∈Icc (a+o) (b+o) → w∈Icc (a+o) (b+o) →
      (∀ u∈Icc (a+o) (b+o),shallowForesightAction G h X v≤shallowForesightAction G h X u) →
      (∀ u∈Icc (a+o) (b+o),shallowForesightAction G h Y w≤shallowForesightAction G h Y u) →
      |(X-v)/h-(Y-w)/h|≤S) →
    ∀ x∈Icc c d,∀ y∈Icc c d, |deriv F x-deriv F y|≤S := by
  intro H U F o G lip slope oscillate x hx y hy
  have act (X v : ℝ) : shallowForesightAction H h X v =
      shallowForesightAction G h (X+o) (v+o)+p*o-p^2*(t-epoch)/2 := by
    dsimp only [shallowForesightAction,H,physicalKSGalileanHeight,G,o]
    rw [show X+p*(t-epoch)-(v+p*(t-epoch))=X-v by ring]
    ring
  have lab (v : ℝ) (hv : v∈Icc a b) : v+o∈Icc (a+o) (b+o) :=
    ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
  have labmin (X v : ℝ)
      (hm : ∀ u∈Icc a b,shallowForesightAction H h X v≤shallowForesightAction H h X u) :
      ∀ u∈Icc (a+o) (b+o),
        shallowForesightAction G h (X+o) (v+o)≤shallowForesightAction G h (X+o) u := by
    intro u hu
    have Hm := hm (u-o) ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    rw [act,act,sub_add_cancel] at Hm
    linarith only [Hm]
  have receiver (z : ℝ) (hz : z∈Icc c d) :
      let X := z+h*deriv F z
      X+o∈Icc (c-h*L+o) (d+h*L+o) ∧
        ∃ v w q : ℝ,v∈Icc a b ∧ w∈Icc a b ∧ q∈Icc (0:ℝ) 1 ∧
         (∀ u∈Icc a b,shallowForesightAction H h X v≤shallowForesightAction H h X u) ∧
         (∀ u∈Icc a b,shallowForesightAction H h X w≤shallowForesightAction H h X u) ∧
         deriv F z=(1-q)*((X-v)/h)+q*((X-w)/h) := by
    let X := z+h*deriv F z
    have R := reverse_joint_local_envelope_derivative H U ab hp Lp lip
      (fun x _=>hasDerivAt_physicalKSGalileanHeight_space φ hφ p epoch t x tp)
      slope (room hz)
    have D := R.2.2.1
    change |X-z|≤h*L at D
    have Hdist := abs_le.mp D
    change X+o∈_ ∧ _
    refine ⟨⟨by linarith only [Hdist.1,hz.1],by linarith only [Hdist.2,hz.2]⟩,?_⟩
    obtain ⟨v,hv,w,hw,q,hq,lmin,rmin,eq⟩ := R.2.2.2
    exact ⟨v,w,q,hv,hw,hq,lmin,rmin,eq⟩
  let X := x+h*deriv F x
  let Y := y+h*deriv F y
  obtain ⟨Xr,v₁,v₂,q,h₁,h₂,hq,m₁,m₂,eqx⟩ := receiver x hx
  obtain ⟨Yr,w₁,w₂,r,g₁,g₂,hr,n₁,n₂,eqy⟩ := receiver y hy
  have pair (v w : ℝ) (hv : v∈Icc a b) (hw : w∈Icc a b)
      (vm : ∀ u∈Icc a b,shallowForesightAction H h X v≤shallowForesightAction H h X u)
      (wm : ∀ u∈Icc a b,shallowForesightAction H h Y w≤shallowForesightAction H h Y u) :
      |(X-v)/h-(Y-w)/h|≤S := by
    have B := oscillate (X+o) Xr (Y+o) Yr (v+o) (w+o)
      (lab v hv) (lab w hw) (labmin X v vm) (labmin Y w wm)
    rwa [show X+o-(v+o)=X-v by ring, show Y+o-(w+o)=Y-w by ring] at B
  change deriv F x=(1-q)*((X-v₁)/h)+q*((X-v₂)/h) at eqx
  change deriv F y=(1-r)*((Y-w₁)/h)+r*((Y-w₂)/h) at eqy
  have left (w : ℝ) (hw : w∈Icc a b)
      (wm : ∀ u∈Icc a b,shallowForesightAction H h Y w≤shallowForesightAction H h Y u) :
      |deriv F x-(Y-w)/h|≤S := by
    rw [eqx]
    exact abs_blend_sub_le hq (pair v₁ w h₁ hw m₁ wm) (pair v₂ w h₂ hw m₂ wm)
  have A : |(Y-w₁)/h-deriv F x|≤S := by rw [abs_sub_comm]; exact left w₁ g₁ n₁
  have B : |(Y-w₂)/h-deriv F x|≤S := by rw [abs_sub_comm]; exact left w₂ g₂ n₂
  have last := abs_blend_sub_le hr A B
  rw [abs_sub_comm,eqy]
  exact last

end KS.Stability
