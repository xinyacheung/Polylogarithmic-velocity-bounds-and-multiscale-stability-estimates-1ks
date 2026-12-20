import KS.Stability.FiniteIntervals.HLActualContactSupport
import KS.Stability.FiniteIntervals.HLContactScale
import KS.Stability.FiniteIntervals.HLCapRingDrop
import KS.Stability.FiniteIntervals.HLActualCapMassOfJets
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Uniform real coordinates for the Gibbs square at the contact.
All four enlarged sides stay inside the true rectangle. -/
theorem finite_HL_locked_cap {a b l h x t y A B E δ temp : ℝ} (ht : t∈Ioo a b)
    (hx : x∈Ioo (l+2*(b-a)) (h-2*(b-a))) (reach : |y-x|≤b-t)
    (hA : 0<A) (hB : 0≤B) (hδ : 0<δ) (hp : 0<temp) (tiny : 3*δ*E≤1) :
    let D := A/Real.sqrt (t-a)+A/Real.sqrt (b-t)+A+B
    let C := 8+2*E
    let ρ := min (t-a) (b-t)/C
    let w := δ*D*ρ
    D≤E → temp*C*(1+E)≤δ*A^2 →
    0<w ∧ temp≤w ∧ 3*w≤ρ ∧
    a<t-3*w ∧ t+3*w<b ∧ l<y-3*w ∧ y+3*w<h ∧
    (∀ s∈Icc (t-3*w) (t+3*w), b-t≤2*(b-s)) ∧ δ^2*A^2/(2*C)≤w^2/(2*ρ) := by
  intro D C ρ w de budget
  have H := finite_HL_contact_scale (M:=1) ht hA hB de
  norm_num at H
  change 0<ρ ∧ 4*ρ≤t-a ∧ 4*ρ≤b-t ∧ _ ∧ A^2/C≤D^2*ρ at H
  obtain ⟨rp,left,right,_,low⟩ := H
  have dp : 0<D := by dsimp [D]; positivity
  have ep := dp.trans_le de
  have cp : 0<C := by dsimp [C]; positivity
  have wp : 0<w := by dsimp [w]; positivity
  have dw : 3*w≤ρ := by
    have H := mul_le_mul_of_nonneg_left de (show 0≤3*δ by positivity)
    have H₂ := mul_le_mul_of_nonneg_right (H.trans tiny) rp.le
    dsimp only [w]; linarith only [H₂]
  have pay : temp≤w := by
    have H₁ := (div_le_iff₀ cp).mp low
    have H₂ := mul_le_mul_of_nonneg_left H₁ hδ.le
    have H₃ := mul_le_mul_of_nonneg_right de (show 0≤δ*D*ρ*C by positivity)
    have H₄ : temp*C*E≤δ*D*ρ*C*E := by nlinarith only [H₂,H₃,budget,mul_nonneg hp.le cp.le]
    exact (le_of_mul_le_mul_right (show temp*(C*E) ≤ w*(C*E) by dsimp only [w]; linarith only [H₄]) (mul_pos cp ep))
  refine ⟨wp,pay,dw,by linarith only [dw,left,rp],by linarith only [dw,right,rp],
    by linarith only [dw,left,hx.1,(abs_le.mp reach).1,ht.2,ht.1],
    by linarith only [dw,left,hx.2,(abs_le.mp reach).2,ht.2,ht.1],?_,?_⟩
  · intro s hs; linarith only [hs.2,dw,right,rp]
  · apply (div_le_div_iff₀ (by positivity : 0<2*C) (by positivity : 0<2*ρ)).mpr
    have H := mul_le_mul_of_nonneg_right ((div_le_iff₀ cp).mp low) (show 0≤2*δ^2*ρ by positivity)
    dsimp only [w]
    linarith only [H]
end KS.Stability

