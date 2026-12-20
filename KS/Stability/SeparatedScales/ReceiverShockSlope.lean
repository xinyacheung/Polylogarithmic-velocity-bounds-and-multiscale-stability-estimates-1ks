import KS.Stability.SeparatedScales.ReceiverEdgeSlopes
import Mathlib.Analysis.Calculus.Deriv.Shift
import KS.Stability.DeepWings.ActualGalileanForesightSpeed
open Set MeasureTheory SchwartzMap
namespace KS.Stability

/-- Genuine velocity of a strong finite marker in the fixed elapsed-time
coordinate of the physical receiver. The source debit is taken at its
two selected minimizing feet. -/
theorem separated_scale_receiver_shock_slope {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (p epoch s u a b h M A E : ℝ) (Z : ℝ→ℝ) (tp : 0<s+u) (hp : 0<h)
    (mp : 0≤M) (ap : 0<A) (ep : 0≤E) :
    let H:=fun t=>physicalKSGalileanHeight φ hφ p epoch (s+t)
    let e:=fun x=>physicalKSHeightLinearTerm φ hφ (s+u) (x+p*(s+u-epoch))
    let F:=fun t=>finiteProtectedHLValue (H t) a b h (Z t)
    Z u∈Ioo (a+2*h*M) (b-2*h*M) →
    (∀ x∈Ioo a b,|physicalKSGalileanVelocity φ hφ p epoch (s+u) x|≤M) →
    (∀ x∈Icc a b,∀ y∈Icc a b,|H u x-H u y|≤M*|x-y|) →
    (∀ x,receiverMinimizer (H u) a b h (Z u) x → |e x|≤E) →
    HasDerivAt Z (deriv Z u) u → HasDerivAt F (deriv F u) u →
    ∀ l r,receiverMinimizer (H u) a b h (Z u) l → receiverMinimizer (H u) a b h (Z u) r →
    2*h*A≤r-l → receiverShockSlope (H u) a b h (Z u) (deriv Z u) A (E/A) := by
  intro H e F inside cap lip cost dz df l r lm rm span
  have lr : l<r:=by nlinarith only [span,mul_pos hp ap]
  let X:=fun v : ℝ=>Z (v-s)
  let F' := fun v=>finiteProtectedHLValue (physicalKSGalileanHeight φ hφ p epoch v) a b h (X v)
  have shift : s+u-s=u:=by ring
  have xval : X (s+u)=Z u:=by dsimp only [X];rw [shift]
  have pull (f : ℝ→ℝ) (v : ℝ) (dd : HasDerivAt f v u) :
      HasDerivAt (fun x=>f (x-s)) v (s+u) := by
    have d : HasDerivAt f v (s+u-s):=shift.symm ▸ dd
    exact d.comp_sub_const (s+u) s
  have dX:=pull Z _ dz
  have FF : (fun v=>F (v-s))=F' := by
    funext v;dsimp only [F,F',H,X];rw [show s+(v-s)=v by ring]
  have dFF:=pull F _ df
  rw [FF] at dFF
  have insideX : X (s+u)∈Ioo (a+2*h*M) (b-2*h*M):=xval.symm ▸ inside
  obtain ⟨pos,speed⟩:=actual_deep_wing_galilean_foresight_speed φ hφ p epoch tp hp mp X dX insideX
    cap lip lm.1 rm.1 lr (by rw [xval];exact lm.2) (by rw [xval];exact rm.2) dFF
  have lock (q : ℝ) (hq : receiverMinimizer (H u) a b h (Z u) q) :=
    (finiteProtectedHL_minimizer_lock hp mp inside lip
      (fun y _=>hasDerivAt_physicalKSGalileanHeight_space φ hφ p epoch (s+u) y tp) cap hq.1 hq.2).2.1
  let U:=physicalKSGalileanVelocity φ hφ p epoch (s+u)
  have ul : U l=(Z u-l)/h:=lock l lm
  have ur : U r=(Z u-r)/h:=lock r rm
  change 0<U l-U r at pos
  change deriv Z u=(U l+U r)/2+(e r-e l)/(U l-U r) at speed
  have gap : A≤((Z u-l)/h-(Z u-r)/h)/2 := by
    field_simp [hp.ne']; linarith only [span]
  refine ⟨l,r,lm,rm,gap,?_⟩
  rw [←ul,←ur,speed,add_sub_cancel_left,abs_div,abs_of_pos pos]
  have num:=(abs_sub _ _).trans (add_le_add (cost r rm) (cost l lm))
  rw [←ul,←ur] at gap
  apply (div_le_div_iff₀ pos ap).mpr
  nlinarith only [mul_le_mul_of_nonneg_right num ap.le,mul_le_mul_of_nonneg_right gap ep]

end KS.Stability
