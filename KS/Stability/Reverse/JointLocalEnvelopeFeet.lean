import KS.Stability.FiniteIntervals.EnvelopeSupportingSlope
import KS.Stability.Estimates.ShallowForesightActualMinimizers
open Set
namespace KS.Stability

/-- A supporting parabola for the restricted envelope exposes both actual
minimizers of the short finite action at the same receiver x+h*p. -/
theorem reverse_joint_local_envelope_feet (H : ℝ → ℝ)
    {a b h x p E l r w : ℝ} (hp : 0<h) (hl : l∈Icc a b) (hr : r∈Icc a b)
    (w0 : 0<w) (w1 : w<1) (bar : x=(1-w)*l+w*r)
    (att : twoFootAction H h x l r w=E)
    (support : ∀ z∈Icc a b,E+p*(z-x)-(z-x)^2/(2*h)≤H z) :
    let X := x+h*p
    (∀ z∈Icc a b,shallowForesightAction H h X l≤shallowForesightAction H h X z) ∧
    (∀ z∈Icc a b,shallowForesightAction H h X r≤shallowForesightAction H h X z) ∧
    p=(1-w)*((X-l)/h)+w*((X-r)/h) := by
  intro X
  let A := shallowForesightAction H h X
  let k := E+h*p^2/2
  have lower (z : ℝ) (hz : z∈Icc a b) : k≤A z := by
    have eq : A z-k=H z-(E+p*(z-x)-(z-x)^2/(2*h)) := by
      dsimp only [A,k,X,shallowForesightAction]
      field_simp
      ring
    linarith only [eq,support z hz]
  have zero : (1-w)*(A l-k)+w*(A r-k)=0 := by
    have eq : (1-w)*(A l-k)+w*(A r-k) =
        twoFootAction H h x l r w-E+p*(x-((1-w)*l+w*r)) := by
      dsimp only [A,k,X,shallowForesightAction,twoFootAction]
      field_simp
      ring
    rw [eq,att,←bar]; ring
  have zeroL : A l=k := by
    have pos := mul_nonneg w0.le (sub_nonneg.mpr (lower r hr))
    by_contra ne
    have pl := mul_pos (sub_pos.mpr w1) (sub_pos.mpr (lt_of_le_of_ne (lower l hl) (Ne.symm ne)))
    linarith only [zero,pos,pl]
  have zeroR : A r=k := by
    rw [zeroL,sub_self,mul_zero,zero_add] at zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left w0.ne')
  refine ⟨fun z hz => zeroL.le.trans (lower z hz),fun z hz => zeroR.le.trans (lower z hz),?_⟩
  dsimp only [X]; field_simp
  linear_combination -bar

/-- A contact point is itself an actual finite short-value minimizing foot. -/
theorem reverse_joint_local_envelope_contact (H : ℝ → ℝ) {a b h x p : ℝ}
    (hp : 0<h) (support : ∀ z∈Icc a b,H x+p*(z-x)-(z-x)^2/(2*h)≤H z) :
    ∀ z∈Icc a b,shallowForesightAction H h (x+h*p) x≤shallowForesightAction H h (x+h*p) z := by
  intro z hz
  have eq : shallowForesightAction H h (x+h*p) z-shallowForesightAction H h (x+h*p) x =
      H z-(H x+p*(z-x)-(z-x)^2/(2*h)) := by
    unfold shallowForesightAction; field_simp; ring
  linarith only [eq,support z hz]

end KS.Stability
