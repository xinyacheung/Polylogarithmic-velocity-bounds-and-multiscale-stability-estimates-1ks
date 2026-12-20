import KS.Stability.SeparatedScales.PolylogPathMeanStep
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Instances.Real.Lemmas
open Set Filter
namespace KS.Stability
/-- Each Hopf--Lax step has an actual whole-line minimizing foot.
Only the parent height slope bound is used to localize the search. -/
theorem polylog_path_minimum (H : ℝ→ℝ) (M h y : ℝ) (mp : 0≤M) (hp : 0<h)
    (cont : Continuous H) (lip : ∀ x,|H x-H y|≤M*|x-y|) :
    let A := fun x => H x+(y-x)^2/(2*h)
    ∃ z : ℝ,(∀ x,A z≤A x) ∧ sInf (Set.range A)=A z := by
  intro A
  let R := 2*h*M+1
  have rp : 0<R := by dsimp [R]; positivity
  let I := Icc (y-R) (y+R)
  have hy : y∈I := ⟨by linarith,by linarith⟩
  have ca : Continuous A := cont.add (((continuous_const.sub continuous_id).pow 2).div_const _)
  obtain ⟨z,hz,best⟩ := isCompact_Icc.exists_isMinOn ⟨y,hy⟩ ca.continuousOn
  have global (x : ℝ) : A z≤A x := by
    by_cases inside : x∈I
    · exact best inside
    have large : 2*h*M≤|x-y| := by
      by_contra! less
      have L := abs_lt.mp less
      apply inside; constructor <;> dsimp only [R] <;> linarith
    have cost : M*|x-y|≤(y-x)^2/(2*h) := by
      rw [le_div_iff₀ (by positivity)]
      have G := mul_le_mul_of_nonneg_right large (abs_nonneg (x-y))
      nlinarith only [G,sq_abs (x-y)]
    have low := (abs_le.mp (lip x)).1
    have zy : A z≤A y := best hy
    dsimp only [A] at zy ⊢
    simp only [sub_self,zero_pow (by decide : 2≠0),zero_div,add_zero] at zy
    linarith
  refine ⟨z,global,le_antisymm (csInf_le ⟨A z,by rintro _ ⟨x,rfl⟩; exact global x⟩ ⟨z,rfl⟩) ?_⟩
  exact le_csInf (Set.range_nonempty A) (by rintro _ ⟨x,rfl⟩; exact global x)

/-- A genuine first minimizing foot sees only the derivative of the
starting height; the endpoint residual is constant under variation of the foot. -/
theorem polylog_first_foot_velocity (H : ℝ→ℝ) (h x y u : ℝ) (hp : 0<h)
    (der : HasDerivAt H u x) (foot : ∀ z,H x+(y-x)^2/(2*h)≤H z+(y-z)^2/(2*h)) :
    (y-x)/h=u := by
  have localMin : IsLocalMin (fun z => H z+(y-z)^2/(2*h)) x := Eventually.of_forall foot
  have d := der.add ((((hasDerivAt_const x y).sub (hasDerivAt_id x)).pow 2).div_const (2*h))
  have Z := localMin.hasDerivAt_eq_zero d
  simp only [zero_sub,Nat.cast_ofNat] at Z
  norm_num [Pi.sub_apply,id_eq] at Z
  field_simp [hp.ne'] at Z ⊢
  linarith


end KS.Stability
