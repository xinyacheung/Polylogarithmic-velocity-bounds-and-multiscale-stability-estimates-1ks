import KS.Stability.FiniteIntervals.ProtectedHLFourthPriced

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

noncomputable def finiteProtectedHLPressureBoundary (u wt psix : ℝ → ℝ)
    (x m V D ν η eps temp edge : ℝ) : ℝ :=
  let P0 := fun y => (psix y-m)*(u y-m)-((u y-m)^2+V)/2
  let G := fun y => (u y-m)^3/3+D^2*(u y-m)
  let K := fun y => (u y-m)^4/12+D^2*(u y-m)^2/2
  let H := fun y => (psix y-m)*K y-(u y-m)^5/15-D^2*(u y-m)^3/3
  let g := fun y => (u y-m)^3/6-V*(u y-m)/2
  let c := 2*ν/(eps*temp)
  ν*deriv (fun y => wt y*(P0 y*iteratedDeriv 2 u y)) x+
    c*deriv (fun y => wt y*(G y*deriv u y)) x-
    (c/temp)*deriv (fun y => wt y*H y) x-
    ν*edge*P0 x*iteratedDeriv 2 u x+
    (c/temp)*edge*H x-c*edge*G x*deriv u x+
    temp*η*deriv (fun y => wt y*((u y-m)*deriv u y)) x+
    η*deriv (fun y => wt y*g y) x-
    temp*η*edge*(u x-m)*deriv u x-η*edge*g x

theorem finiteProtectedHL_anti_moment_cost {phi v V D : ℝ}
    (hv : |v|≤2) (hphi : |phi|≤D) :
    phi^2*v^2+v^4+V^2+V*v^2≤4*(D^2+v^4+V^2) := by
  have hv₂ : v^2≤4 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hv 2
    norm_num only [sq_abs] at h
    exact h
  have hphi₂ : phi^2≤D^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg phi) hphi 2
    simpa only [sq_abs] using h
  have hp := mul_le_mul hphi₂ hv₂ (sq_nonneg v) (sq_nonneg D)
  nlinarith only [hp,sq_nonneg (v^2-V),sq_nonneg (v^2),sq_nonneg V]

/-- Joint fourth/anti-diffusive central-pressure payment. The total
charge is five epsilon of one graph; the eta^2/nu term remains explicit. -/
theorem finiteProtectedHL_full_pressure_payment {u wt psix : ℝ → ℝ}
    {x m V D B C psixx ν η eps temp edge : ℝ}
    (htemp : 0<temp) (hν : 0<ν) (heps : 0<eps) (hη : 0≤η) (hV : 0≤V)
    (hw : 0≤wt x) (hphi : |psix x-m|≤D) (hconc : psixx≤0)
    (hv : |u x-m|≤2) (hDB : D≤B) (hB : 1≤B)
    (hcurv : |temp*psixx|≤C*D^2)
    (hc : ContDiff ℝ 3 u) (hψ : HasDerivAt psix psixx x)
    (hwt : HasDerivAt wt (wt x*(psix x-u x)/temp+edge) x) :
    let P0 := (psix x-m)*(u x-m)-((u x-m)^2+V)/2
    wt x*(ν*(P0*iteratedDeriv 3 u x-(psix x-u x)*deriv u x*iteratedDeriv 2 u x)+
      temp*η*(deriv u x)^2+η*P0*deriv u x)≤
      5*eps*temp*ν*wt x*(iteratedDeriv 2 u x)^2+
      ((ν/temp^3)*finiteProtectedHLFourthCostCoefficient B C eps+4*η/temp)*
        wt x*(D^2+(u x-m)^4+V^2)+
      (temp*η^2/(4*eps*ν))*wt x*(u x-m)^2+
      finiteProtectedHLPressureBoundary u wt psix x m V D ν η eps temp edge := by
  intro P0
  have hf := finiteProtectedHL_fourth_order_priced htemp hν heps hw hphi hconc
    hv hDB hB hcurv hc hψ hwt (V := V)
  have ha := finiteProtectedHL_antidiffusive_pointwise_payment (m := m) htemp hν heps hη hV hw
    (hc.of_le (by norm_num : (2 : ℕ∞ω)≤3)) hwt
  have ham := mul_le_mul_of_nonneg_left
    (finiteProtectedHL_anti_moment_cost (V := V) hv hphi)
    (show 0≤(η/temp)*wt x by positivity)
  dsimp only at hf ha
  unfold finiteProtectedHLPressureBoundary
  dsimp only [P0]
  simp only [div_eq_mul_inv] at hf ha ham ⊢
  nlinarith only [hf,ha,ham]


end KS.Stability
