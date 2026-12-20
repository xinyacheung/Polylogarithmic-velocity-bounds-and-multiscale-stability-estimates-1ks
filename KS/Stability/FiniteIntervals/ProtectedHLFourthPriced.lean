import KS.Stability.FiniteIntervals.ProtectedHLFourthPayment
import KS.Stability.FiniteIntervals.ProtectedHLFourthCostBudget

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- Full fourth-order cost in a single moment currency. The cap curvature
condition is explicit; no integral cap normalization is presupposed. -/
theorem finiteProtectedHL_fourth_order_priced {u wt psix : ℝ → ℝ}
    {x m V D B C psixx ν eps temp edge : ℝ}
    (htemp : 0<temp) (hν : 0<ν) (heps : 0<eps)
    (hw : 0≤wt x) (hphi : |psix x-m|≤D) (hconc : psixx≤0)
    (hv : |u x-m|≤2) (hDB : D≤B) (hB : 1≤B)
    (hcurv : |temp*psixx|≤C*D^2)
    (hc : ContDiff ℝ 3 u) (hψ : HasDerivAt psix psixx x)
    (hwt : HasDerivAt wt (wt x*(psix x-u x)/temp+edge) x) :
    let P0 := fun y => (psix y-m)*(u y-m)-((u y-m)^2+V)/2
    let G := fun y => (u y-m)^3/3+D^2*(u y-m)
    let K := fun y => (u y-m)^4/12+D^2*(u y-m)^2/2
    let H := fun y => (psix y-m)*K y-(u y-m)^5/15-D^2*(u y-m)^3/3
    let c := 2*ν/(eps*temp)
    ν*wt x*(P0 x*iteratedDeriv 3 u x-(psix x-u x)*deriv u x*iteratedDeriv 2 u x)≤
      4*eps*temp*ν*wt x*(iteratedDeriv 2 u x)^2+
      (ν/temp^3)*wt x*finiteProtectedHLFourthCostCoefficient B C eps*
        (D^2+(u x-m)^4+V^2)+
      ν*deriv (fun y => wt y*(P0 y*iteratedDeriv 2 u y)) x+
      c*deriv (fun y => wt y*(G y*deriv u y)) x-
      (c/temp)*deriv (fun y => wt y*H y) x-
      ν*edge*P0 x*iteratedDeriv 2 u x+
      (c/temp)*edge*H x-c*edge*G x*deriv u x := by
  intro P0 G K H c
  have hraw := finiteProtectedHL_fourth_order_pointwise_payment htemp hν heps
    hw hphi hconc hc hψ hwt (V := V)
  change ν*wt x*(P0 x*iteratedDeriv 3 u x-(psix x-u x)*deriv u x*iteratedDeriv 2 u x)≤
    4*eps*temp*ν*wt x*(iteratedDeriv 2 u x)^2+
    (ν*psixx^2/(4*eps*temp))*wt x*(u x-m)^2+
    (ν/(4*eps*temp^3))*wt x*((psix x-u x)*P0 x)^2+
    (ν/(eps^3*temp^3))*wt x*(G x)^2+
    (c/temp^2)*wt x*|(psix x-u x)*H x|+
    ν*deriv (fun y => wt y*(P0 y*iteratedDeriv 2 u y)) x+
    c*deriv (fun y => wt y*(G y*deriv u y)) x-
    (c/temp)*deriv (fun y => wt y*H y) x-
    ν*edge*P0 x*iteratedDeriv 2 u x+
    (c/temp)*edge*H x-c*edge*G x*deriv u x at hraw
  have hb := finiteProtectedHL_fourth_cost_budget (V := V) heps hv hphi hDB hB hcurv
  have hbw := mul_le_mul_of_nonneg_left hb
    (show 0≤(ν/temp^3)*wt x by positivity)
  have hprice :
    (ν*psixx^2/(4*eps*temp))*wt x*(u x-m)^2+
    (ν/(4*eps*temp^3))*wt x*((psix x-u x)*P0 x)^2+
    (ν/(eps^3*temp^3))*wt x*(G x)^2+
    (c/temp^2)*wt x*|(psix x-u x)*H x|≤
      (ν/temp^3)*wt x*finiteProtectedHLFourthCostCoefficient B C eps*
        (D^2+(u x-m)^4+V^2) := by
    have hsub : psix x-u x=(psix x-m)-(u x-m) := by ring
    rw [hsub]
    convert hbw using 1 <;> (try simp only [P0,G,H,K,c]) <;>
      field_simp [htemp.ne',heps.ne']
  linarith only [hraw,hprice]


end KS.Stability
