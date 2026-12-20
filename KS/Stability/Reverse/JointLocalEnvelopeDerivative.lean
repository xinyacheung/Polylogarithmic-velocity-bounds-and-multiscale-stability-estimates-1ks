import KS.Stability.Reverse.JointLocalEnvelopeReceiver
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Set Filter
open scoped Topology
namespace KS.Stability

/-- Identify the actual derivative of the restricted envelope with its
support speed, on the very rectangle where the height is controlled. -/
theorem reverse_joint_local_envelope_derivative (H U : ℝ→ℝ)
    {a b h L K x : ℝ} (ab : a≤b) (hp : 0<h) (lp : 0<L)
    (lip : ∀ y∈Icc a b,∀ z∈Icc a b, |H y-H z|≤L*|y-z|)
    (diff : ∀ z∈Ioo a b,HasDerivAt H (U z) z)
    (ul : ∀ y∈Ioo a b,∀ z∈Ioo a b, |U y-U z|≤K*|y-z|)
    (hx : x∈Ioo (a+4*h*L) (b-4*h*L)) :
    let C := twoFootEnvelopeIn H h a b
    let p := deriv C x
    let X := x+h*p
    HasDerivAt (fun z => H z-C z) (U x-p) x ∧
    (∀ z∈Icc a b,C x+p*(z-x)-(z-x)^2/(2*h)≤H z) ∧ |X-x|≤h*L ∧
    ∃ l∈Icc a b,∃ r∈Icc a b,∃ w∈Icc (0:ℝ) 1,
      (∀ z∈Icc a b,shallowForesightAction H h X l≤shallowForesightAction H h X z) ∧
      (∀ z∈Icc a b,shallowForesightAction H h X r≤shallowForesightAction H h X z) ∧
      p=(1-w)*((X-l)/h)+w*((X-r)/h) := by
  intro C p X
  have pos : 0<4*h*L := by positivity
  have xi : x∈Ioo a b := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have dC := ((finiteTwoFoot_local_slope_lipschitz ab hp lp.le lip diff ul).1 x hx).1.hasDerivAt
  change HasDerivAt C p x at dC
  refine ⟨(diff x xi).fun_sub dC,?_⟩
  obtain ⟨v,_,sup⟩ := twoFootEnvelopeIn_has_supporting_parabola ab hp lp lip ⟨hx.1.le,hx.2.le⟩ (diff x xi)
  let A := fun z : ℝ => C x+v*(z-x)-(z-x)^2/(2*h)
  have lower (z : ℝ) (hz : z∈Icc a b) : A z≤C z := by
    refine finiteTwoFoot_ge_lower_parabola (p:=v-(z-x)/h) hz ?_
    intro y hy
    have eq : A z+(v-(z-x)/h)*(y-z)-(y-z)^2/(2*h)=A y := by dsimp only [A]; field_simp; ring
    rw [eq]; exact sup y hy
  have ex : A x=C x := by simp [A]
  have min : IsLocalMin (fun z => C z-A z) x := by
    filter_upwards [Ioo_mem_nhds xi.1 xi.2] with z hz
    change C x-A x≤C z-A z
    rw [ex,sub_self]; exact sub_nonneg.mpr (lower z ⟨hz.1.le,hz.2.le⟩)
  have dx := (hasDerivAt_id x).sub_const x
  have dA : HasDerivAt A v x := by
    convert (((dx.const_mul v).const_add (C x)).fun_sub ((dx.pow 2).div_const (2*h))) using 1 <;> simp [A]
  have eq := min.hasDerivAt_eq_zero (dC.fun_sub dA)
  have same := sub_eq_zero.mp eq
  have P : ∀ z∈Icc a b,C x+p*(z-x)-(z-x)^2/(2*h)≤H z := same ▸ sup
  exact ⟨P,reverse_joint_local_envelope_receiver H ab hp lp lip hx P⟩

end KS.Stability
