import KS.Stability.Ritz.ModeLedgerTransfer

namespace KS.Stability.RitzModeLedger

/-- Curvature energy outside the retained interval receives the same true
weight floor. Spatial and mode truncations charge the full original energy once. -/
theorem whole_margin {E A B W weighted step rest cross cut finite trueSchur : ℝ}
    (a0 : 0≤A) (b0 : 0≤B) (partition : A+B≤E) (floor : 0.62*A≤W)
    (weights : W+0.62*(E-A)≤weighted)
    (step_price : -(0.00075:ℝ)*A≤(47/50)*W+step)
    (rest_price : -(0.1:ℝ)*B≤rest)
    (mixed : |cross|≤(1.6*0.005547)*Real.sqrt B*Real.sqrt A)
    (split : cut=step+rest+2*cross)
    (spatial : |finite-cut|≤0.003*E)
    (modes : |trueSchur-finite|≤(1/10^6)*E) :
    0.03*E≤weighted+trueSchur := by
  have ab := Real.sq_sqrt a0
  have bb := Real.sq_sqrt b0
  have crossBound : -(4*(1.6*0.005547)^2*A+B/4)≤2*cross := by
    nlinarith only [(abs_le.mp mixed).1,sq_nonneg (2*(1.6*0.005547)*Real.sqrt A-Real.sqrt B/2),ab,bb]
  linarith only [a0,b0,partition,floor,weights,step_price,rest_price,crossBound,split,
    (abs_le.mp spatial).1,(abs_le.mp modes).1]

end KS.Stability.RitzModeLedger