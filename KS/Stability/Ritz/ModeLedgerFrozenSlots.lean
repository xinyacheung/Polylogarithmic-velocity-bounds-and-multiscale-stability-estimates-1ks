import KS.Stability.Ritz.ModeLedgerJetEnvelope
import KS.Stability.Ritz.QuarticSlots
open Set MeasureTheory
namespace KS.Stability.RitzModeLedger

theorem frozen_slots (Φ:ℝ→ℝ) (cf:ContDiff ℝ 6 Φ) (range:∀ x,|Φ x|≤31/25)
    (wave:∀ x,iteratedDeriv 4 Φ x+Φ x*deriv Φ x=0) :
    let w:=fun x=>flankReferenceProfile (31/25) (5/4) (Φ x)
    let b:=fun x=> -(2*iteratedDeriv 2 w x)
    let v:=fun x=>(iteratedDeriv 4 w x+(0:ℝ)*iteratedDeriv 2 w x-deriv (w*Φ) x)/2
    let W:=fun x=>1-(3/20:ℝ)*(Φ x)^4
    let B:=fun x=>(3/10:ℝ)*iteratedDeriv 2 (fun y=>(Φ y)^4) x
    let A:=fun x=> -(3/40:ℝ)*iteratedDeriv 4 (fun y=>(Φ y)^4) x-(1/2:ℝ)*deriv Φ x+
      (3/40:ℝ)*deriv (fun y=>(Φ y)^5) x-(0/4)*B x
    w=W ∧ b=B ∧ v=A := by
  intro w b v W B A
  let h0 : (0:ℝ)≤31/25:=by norm_num
  let h1 : (31/25:ℝ)<5/4:=by norm_num
  let u:=fun x=>1-3*(Φ x)^4/20
  have wu:w=u:=funext (fun x=>flankReferenceProfile_on_core h0 h1 (range x))
  have C:ContDiff ℝ 4 Φ:=cf.of_le (by decide)
  have eq (x:ℝ) : (u x,-2*iteratedDeriv 2 u x,(iteratedDeriv 4 u x-deriv (u*Φ) x)/2)
      =(u x,B x,A x) := by
    have H:=shock_ritz_quartic_slots h0 h1 Φ C range x (wave x)
    have K := (reverse_joint_quartic_wave_form h0 h1 Φ C range x (wave x)).symm.trans H
    simpa only [A,B,u,zero_div,zero_mul,sub_zero] using K
  refine ⟨?_,?_,?_⟩
  · rw [wu];funext x;dsimp only [u,W];ring
  · funext x;dsimp only [b];rw [wu];simpa only [neg_mul] using congrArg (fun t:ℝ×ℝ×ℝ=>t.2.1) (eq x)
  · funext x;dsimp only [v];rw [wu];simpa only [zero_mul,add_zero] using congrArg (fun t:ℝ×ℝ×ℝ=>t.2.2) (eq x)

theorem frozen_slot_decay (Φ:ℝ→ℝ) (cf:ContDiff ℝ 6 Φ) (range:∀ x,|Φ x|≤31/25)
    (jets:∀ x,∀ j:ℕ,1≤j → j≤4 → |iteratedDeriv j Φ x|≤100*Real.exp (-(1/3:ℝ)*|x|)) :
    let B:=fun x=>(3/10:ℝ)*iteratedDeriv 2 (fun y=>(Φ y)^4) x
    let A:=fun x=> -(3/40:ℝ)*iteratedDeriv 4 (fun y=>(Φ y)^4) x-(1/2:ℝ)*deriv Φ x+
      (3/40:ℝ)*deriv (fun y=>(Φ y)^5) x-(0/4)*B x
    ∃ Ct:ℝ,0≤Ct ∧ ∀ x,|B x|≤Ct*Real.exp (-(1/3:ℝ)*|x|) ∧ |A x|≤Ct*Real.exp (-(1/3:ℝ)*|x|) := by
  intro B A
  obtain ⟨Ct,cp,dom⟩:=shock_ritz_decaying_coefficients (M:=100) (by norm_num)
  refine ⟨Ct,cp,?_⟩;intro x
  let J := fun j:ℕ=>iteratedDeriv j Φ
  have H (j:ℕ) (hj:j<6) (y:ℝ):HasDerivAt (J j) (J (j+1) y) y := by
    dsimp only [J];rw [iteratedDeriv_succ]
    exact (cf.differentiable_iteratedDeriv j (by exact_mod_cast hj) y).hasDerivAt
  have d0 (y:ℝ):HasDerivAt Φ (J 1 y) y:=by simpa only [J,iteratedDeriv_zero] using H 0 (by decide) y
  obtain ⟨d2,d4,d5⟩:=shock_ritz_quartic_polynomial Φ (J 1) (J 2) (J 3) (J 4)
    d0 (H 1 (by decide)) (H 2 (by decide)) (H 3 (by decide)) x
  let δ:=Real.exp (-(1/3:ℝ)*|x|)
  have cap:|Φ x|≤100:=(range x).trans (by norm_num)
  have D:=dom (Φ x) (J 1 x) (J 2 x) (J 3 x) (J 4 x) δ (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))) cap
    (jets x 1 (by decide) (by decide)) (jets x 2 (by decide) (by decide))
    (jets x 3 (by decide) (by decide)) (jets x 4 (by decide) (by decide))
  dsimp only [A,B]
  rw [d2,d4,d5,(d0 x).deriv]
  simpa only [zero_div,zero_mul,sub_zero] using D

end KS.Stability.RitzModeLedger
