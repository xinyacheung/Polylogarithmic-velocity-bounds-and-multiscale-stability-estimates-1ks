import KS.Stability.FiniteIntervals.HLPhysicalGauge
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- The actual normalized comparison defect is precisely the reweighted
defect on the original, fixed physical interval at an arbitrary parent epoch. -/
theorem finite_HL_lower_coordinate (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch s u v x r L τ : ℝ) (hr : 0<r) (lp : 0<L) (hτ : 0<τ) (hs : 0<s) (huv : u≤v) :
    let b := τ/L
    let l := (u-x)/(r*L)
    let h := (v-x)/(r*L)
    let F := finiteProtectedHLSlowHeight φ hφ p s (p*(s-epoch)+x) r L
    let H := physicalKSGalileanHeight φ hφ p epoch
    L*(finiteProtectedHLValue (F 0) l h b 0-F b 0)=
      r^2*(finiteProtectedHLValue (H s) u v (r^4*τ) x-H (s+r^4*τ) x) := by
  intro b l h F H
  let k := p*(s-epoch)
  let Hs := physicalKSGalileanHeight φ hφ p s
  let X := fun z => k+x+r*(L*z)
  have wp := mul_pos hr lp
  have lh : l≤h := div_le_div_of_nonneg_right (sub_le_sub_right huv x) wp.le
  have tpos : 0<b := div_pos hτ lp
  have Xl : X l=k+u := by dsimp [X,l]; field_simp [hr.ne',lp.ne']; ring
  have Xh : X h=k+v := by dsimp [X,h]; field_simp [hr.ne',lp.ne']; ring
  have X0 : X 0=k+x := by dsimp [X]; ring
  have Lb : L*b=τ := by dsimp [b]; field_simp
  have hc : Continuous (Hs s) := continuous_iff_continuousAt.mpr (fun z =>
    (hasDerivAt_physicalKSGalileanHeight_space φ hφ p s s z hs).continuousAt)
  have Q := finite_HL_value_rescale (Hs s) hc (k+x) r L b l h 0 hr lp tpos lh
  have birth : F 0=(fun z => (r^2/L)*Hs s (X z)) := by
    funext z; simp only [F,finiteProtectedHLSlowHeight,mul_zero,add_zero,Hs,X,k]
  have term : F b 0=(r^2/L)*Hs (s+r^4*τ) (k+x) := by
    change (r^2/L)*Hs (s+r^4*(L*b)) (X 0)=_; rw [Lb,X0]
  change finiteProtectedHLValue (fun z => (r^2/L)*Hs s (X z)) l h b 0=
    (r^2/L)*finiteProtectedHLValue (Hs s) (X l) (X h) (r^4*(L*b)) (X 0) at Q
  rw [Lb,Xl,Xh,X0] at Q
  have E := finite_HL_defect_epoch φ hφ p epoch s (r^4*τ) u v x hs (mul_pos (pow_pos hr _) hτ) huv
  change H (s+r^4*τ) x-finiteProtectedHLValue (H s) u v (r^4*τ) x=
    Hs (s+r^4*τ) (k+x)-finiteProtectedHLValue (Hs s) (k+u) (k+v) (r^4*τ) (k+x) at E
  rw [birth,Q,term,←mul_sub,←mul_assoc,show L*(r^2/L)=r^2 by field_simp [lp.ne']]
  linarith only [congrArg (fun z : ℝ => r^2*z) E]
end KS.Stability
