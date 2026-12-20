import KS.Stability.Reverse.JointLocalEnvelopeDerivative
open Set
namespace KS.Stability

/-- An isolated wing's finite-foot velocity spread transfers to the
actual restricted-envelope derivative on its physical interior. The
short receiver for each physical point is within h L of that point. -/
theorem reverse_joint_local_physical_wing (H U : ℝ→ℝ)
    {a b h L K A B E : ℝ} (ab : a≤b) (hp : 0<h) (lp : 0<L)
    (lip : ∀ y∈Icc a b,∀ z∈Icc a b, |H y-H z|≤L*|y-z|)
    (diff : ∀ z∈Ioo a b,HasDerivAt H (U z) z)
    (ul : ∀ y∈Ioo a b,∀ z∈Ioo a b, |U y-U z|≤K*|y-z|)
    (room : Icc A B⊆Ioo (a+4*h*L) (b-4*h*L))
    (osc : ∀ x∈Icc (A-h*L) (B+h*L),∀ y∈Icc (A-h*L) (B+h*L),
      ∀ v∈Icc a b,∀ w∈Icc a b,
      (∀ z∈Icc a b,shallowForesightAction H h x v≤shallowForesightAction H h x z) →
      (∀ z∈Icc a b,shallowForesightAction H h y w≤shallowForesightAction H h y z) →
      |(x-v)/h-(y-w)/h|≤E) :
    let C := twoFootEnvelopeIn H h a b
    (∀ x∈Icc A B,HasDerivAt (fun z => H z-C z) (U x-deriv C x) x) ∧
    ∀ x∈Icc A B,∀ y∈Icc A B, |deriv C x-deriv C y|≤E := by
  intro C
  have data (x : ℝ) (hx : x∈Icc A B) := reverse_joint_local_envelope_derivative H U ab hp lp lip diff ul (room hx)
  refine ⟨fun x hx => (data x hx).1,?_⟩
  have blend {u v w P E : ℝ} (hw : w∈Icc (0:ℝ) 1) (hu : |u-P|≤E) (hv : |v-P|≤E) :
      |(1-w)*u+w*v-P|≤E := by
    have H₁ := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 (sub_nonneg.mpr hw.2)
    have H₂ := mul_le_mul_of_nonneg_left (abs_le.mp hu).2 (sub_nonneg.mpr hw.2)
    have H₃ := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hw.1
    have H₄ := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 hw.1
    exact abs_le.mpr ⟨by nlinarith only [H₁,H₃],by nlinarith only [H₂,H₄]⟩
  intro x hx y hy
  let X := x+h*deriv C x
  let Y := y+h*deriv C y
  have rad (x : ℝ) (hx : x∈Icc A B) :
      x+h*deriv C x∈Icc (A-h*L) (B+h*L) := by
    have r := abs_le.mp (data x hx).2.2.1
    change -(h*L)≤x+h*deriv C x-x ∧ x+h*deriv C x-x≤h*L at r
    constructor <;> linarith [r.1,r.2,hx.1,hx.2]
  obtain ⟨v,hv,w,hw,s,hs,vm,wm,ex⟩ := (data x hx).2.2.2
  obtain ⟨l,hl,r,hr,t,ht,lm,rm,ey⟩ := (data y hy).2.2.2
  have pair (o : ℝ) (ho : o∈Icc a b)
      (om : ∀ z∈Icc a b,shallowForesightAction H h Y o≤shallowForesightAction H h Y z) :
      |deriv C x-(Y-o)/h|≤E := by
    have com := blend hs (osc X (rad x hx) Y (rad y hy) v hv o ho vm om)
      (osc X (rad x hx) Y (rad y hy) w hw o ho wm om)
    change deriv C x=(1-s)*((X-v)/h)+s*((X-w)/h) at ex
    rwa [←ex] at com
  have endp := blend ht (by simpa only [abs_sub_comm ((Y-l)/h)] using pair l hl lm)
    (by simpa only [abs_sub_comm ((Y-r)/h)] using pair r hr rm)
    (P:=deriv C x) (u:=(Y-l)/h) (v:=(Y-r)/h)
  change deriv C y=(1-t)*((Y-l)/h)+t*((Y-r)/h) at ey
  rwa [←ey,abs_sub_comm] at endp

end KS.Stability
