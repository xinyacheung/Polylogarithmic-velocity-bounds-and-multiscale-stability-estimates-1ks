import KS.Stability.FiniteIntervals.ProtectedHLCentralStress

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

theorem finiteProtectedHL_antidiffusive_young {temp η ν eps v z : ℝ}
    (htemp : 0<temp) (hν : 0<ν) (heps : 0<eps) :
    -temp*η*v*z≤eps*temp*ν*z^2+temp*η^2/(4*eps*ν)*v^2 := by
  apply (mul_le_mul_iff_right₀ (show 0<4*eps*ν by positivity)).mp
  field_simp [heps.ne',hν.ne']
  nlinarith only [mul_nonneg htemp.le (sq_nonneg (2*eps*ν*z+η*v))]

theorem finiteProtectedHL_cubic_cost {phi v V : ℝ} (hV : 0≤V) :
    |(phi-v)*(v^3/6-V*v/2)|≤phi^2*v^2+v^4+V^2+V*v^2 := by
  apply abs_le.mpr
  constructor <;> nlinarith only [sq_nonneg (phi*v-v^2),sq_nonneg (phi*v+v^2),
    sq_nonneg (phi*v-V),sq_nonneg (phi*v+V),sq_nonneg (phi*v),sq_nonneg (v^2),
    sq_nonneg V,mul_nonneg hV (sq_nonneg v)]

/-- The central cubic primitive keeps the same V as P0. Its complete
cutoff ring term is explicit, rather than silently discarded. -/
theorem finiteProtectedHL_cubic_weight_pair {u wt : ℝ → ℝ}
    {x m V ψx η temp edge : ℝ} (htemp : temp≠0)
    (hu : HasDerivAt u (deriv u x) x)
    (hwt : HasDerivAt wt (wt x*(ψx-u x)/temp+edge) x) :
    let g := fun y => (u y-m)^3/6-V*(u y-m)/2
    (η/2)*wt x*((u x-m)^2-V)*deriv u x=
      η*deriv (fun y => wt y*g y) x-
      (η/temp)*wt x*(ψx-u x)*g x-η*edge*g x := by
  intro g
  have hv := hu.sub_const m
  have hG : HasDerivAt g (((u x-m)^2-V)/2*deriv u x) x := by
    have hh := ((hv.fun_pow 3).div_const (6 : ℝ)).fun_sub ((hv.const_mul V).div_const (2 : ℝ))
    apply hh.congr_deriv
    norm_num
    ring
  rw [(hwt.fun_mul hG).deriv]
  field_simp [htemp]; ring

/-- Payment before removing the exact boundary divergences. Only eps of
the SAME temp*nu*u_xx^2 graph is spent. The remaining large parameter is
temp*(eta^2/nu)*v^2, which is not assumed small without the D barrier. -/
theorem finiteProtectedHL_antidiffusive_pointwise_payment {u wt : ℝ → ℝ}
    {x m V ψx η ν eps temp edge : ℝ}
    (htemp : 0<temp) (hν : 0<ν) (heps : 0<eps) (hη : 0≤η) (hV : 0≤V)
    (hw : 0≤wt x) (hc : ContDiff ℝ 2 u)
    (hwt : HasDerivAt wt (wt x*(ψx-u x)/temp+edge) x) :
    let v := u x-m
    let g := fun y => (u y-m)^3/6-V*(u y-m)/2
    wt x*(temp*η*(deriv u x)^2+η*((ψx-m)*v-(v^2+V)/2)*deriv u x)≤
      eps*temp*ν*wt x*(iteratedDeriv 2 u x)^2+
      (temp*η^2/(4*eps*ν))*wt x*v^2+
      (η/temp)*wt x*((ψx-m)^2*v^2+v^4+V^2+V*v^2)+
      temp*η*deriv (fun y => wt y*((u y-m)*deriv u y)) x+
      η*deriv (fun y => wt y*g y) x-
      temp*η*edge*v*deriv u x-η*edge*g x := by
  intro v g
  have hpair := finiteProtectedHL_antidiffusive_pair htemp.ne' hc hwt
    (m := m) (V := V) (η := η)
  have hcubic := finiteProtectedHL_cubic_weight_pair htemp.ne'
    ((hc.differentiable (by norm_num) x).hasDerivAt) hwt (m := m) (V := V) (η := η)
  have hY := mul_le_mul_of_nonneg_left
    (finiteProtectedHL_antidiffusive_young htemp hν heps
      (η := η) (v := v) (z := iteratedDeriv 2 u x)) hw
  have hC := (neg_le_abs ((ψx-u x)*g x)).trans
    (by simpa only [g,v,show ψx-u x=(ψx-m)-(u x-m) by ring] using
      (finiteProtectedHL_cubic_cost (phi := ψx-m) (v := v) hV))
  have hCw := mul_le_mul_of_nonneg_left hC
    (show 0≤(η/temp)*wt x by positivity)
  dsimp only [v,g] at *
  rw [hpair,hcubic]
  nlinarith only [hY,hCw]


end KS.Stability
