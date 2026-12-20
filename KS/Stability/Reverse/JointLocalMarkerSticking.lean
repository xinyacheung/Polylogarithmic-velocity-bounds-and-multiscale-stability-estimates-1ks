import KS.Stability.Reverse.JointLocalParentGrid
import KS.Stability.Reverse.JointLocalMarkerOrder
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Set Filter MeasureTheory
namespace KS.Stability

/-- Two true finite markers in one parent have a one-sided differential
bound on their squared distance. Meeting at any elapsed time implies
sticking throughout the rest of the same protected evolution. -/
theorem reverse_joint_local_marker_sticking (H : ℝ→ℝ→ℝ) (X Y : ℝ→ℝ)
    {a b h T u v : ℝ} (hp : 0<h) (hu : 0≤u) (uv : u≤v) (vt : v≤T)
    (hc : ∀ t∈Icc 0 T, ContinuousOn (H t) (Icc a b))
    (xa : AbsolutelyContinuousOnInterval X 0 T) (ya : AbsolutelyContinuousOnInterval Y 0 T)
    (vx : actualFiniteMarkerVelocity H a b h T X) (vy : actualFiniteMarkerVelocity H a b h T Y) :
    (Y v-X v)^2*Real.exp (-(2/h)*v)≤(Y u-X u)^2*Real.exp (-(2/h)*u) ∧
    (Y u=X u → Y v=X v) := by
  let D := fun t => Y t-X t
  let w := fun t : ℝ => Real.exp (-(2/h)*t)
  let W := fun t => D t*D t*w t
  have t0 := hu.trans (uv.trans vt)
  have DA : AbsolutelyContinuousOnInterval D 0 T := ya.sub xa
  have wc : ContDiff ℝ 1 w := by dsimp only [w]; fun_prop
  have WA : AbsolutelyContinuousOnInterval W u v := ((DA.fun_mul DA).fun_mul wc.contDiffOn.absolutelyContinuousOnInterval).mono
    (by rw [uIcc_of_le uv,uIcc_of_le t0]; exact Icc_subset_Icc hu vt)
  have rate : ∀ᵐ t : ℝ,t∈Icc u v → deriv W t≤0 := by
    filter_upwards [vx,vy,xa.ae_differentiableAt,ya.ae_differentiableAt] with t xvel yvel xd yd
    intro ht
    have mem : t∈Icc 0 T := ⟨hu.trans ht.1,ht.2.trans vt⟩
    have hX := xd (by rwa [uIcc_of_le t0]); have hY := yd (by rwa [uIcc_of_le t0])
    let d := deriv Y t-deriv X t
    have db : D t*d ≤ D t*(D t/h) := by
      rcases lt_trichotomy (X t) (Y t) with lt|eq|gt
      · have z := reverse_joint_local_marker_order (H t) hp lt (hc t mem) (p:=deriv X t) (q:=deriv Y t) (by
          intro o ho
          rcases Set.mem_insert_iff.mp ho with rfl|e
          · exact xvel mem
          · rcases Set.mem_singleton_iff.mp e with rfl; exact yvel mem)
        exact mul_le_mul_of_nonneg_left z (sub_nonneg.mpr lt.le)
      · simp [D,eq]
      · have z := reverse_joint_local_marker_order (H t) hp gt (hc t mem) (p:=deriv Y t) (q:=deriv X t) (by
          intro o ho
          rcases Set.mem_insert_iff.mp ho with rfl|e
          · exact yvel mem
          · rcases Set.mem_singleton_iff.mp e with rfl; exact xvel mem)
        have z' : D t/h≤d := by dsimp only [D,d]; linarith only [z,show (X t-Y t)/h= -((Y t-X t)/h) by ring]
        exact mul_le_mul_of_nonpos_left z' (sub_nonpos.mpr gt.le)
    have dd : HasDerivAt D d t := hY.hasDerivAt.fun_sub hX.hasDerivAt
    have wd : HasDerivAt w (w t*(-(2/h))) t := by
      simpa only [w,mul_one,id_eq] using (((hasDerivAt_id t).const_mul (-(2/h))).exp)
    have eq := ((dd.fun_mul dd).fun_mul wd).deriv
    change deriv W t=(d*D t+D t*d)*w t+(D t*D t)*(w t*(-(2/h))) at eq
    rw [eq]
    have nw : 0≤w t := (Real.exp_pos _).le
    nlinarith only [mul_le_mul_of_nonneg_right db nw,
      show (D t*(D t/h))*w t*2=(D t*D t)*(w t*(2/h)) by ring]
  have N : deriv W ≤ᵐ[volume.restrict (Icc u v)] (fun _ => 0) := (ae_restrict_iff' measurableSet_Icc).2 rate
  have I := intervalIntegral.integral_mono_ae_restrict uv WA.intervalIntegrable_deriv
    (intervalIntegrable_const (μ:=volume) (c:=(0:ℝ))) N
  rw [WA.integral_deriv_eq_sub] at I
  simp at I
  have bound : (Y v-X v)^2*w v≤(Y u-X u)^2*w u := by simpa only [W,D,pow_two] using I
  refine ⟨bound,?_⟩
  intro meet
  rw [meet,sub_self,zero_pow (by decide : 2≠0),zero_mul] at bound
  have fin := nonpos_of_mul_nonpos_left bound (Real.exp_pos _)
  nlinarith only [fin,sq_nonneg (Y v-X v)]

end KS.Stability
