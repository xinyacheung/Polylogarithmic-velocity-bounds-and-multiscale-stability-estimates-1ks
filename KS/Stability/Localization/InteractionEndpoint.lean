import KS.Stability.Localization.InteractionSpacePair
import KS.Stability.Localization.InteractionActualWeights
import KS.Stability.Localization.InteractionDual
open Set MeasureTheory
namespace KS.Stability
/-- A true finite time endpoint of the interaction, with its weight
family chosen at that endpoint and uniform actual mass on radius 6B. -/
theorem local_interaction_endpoint :
    ∃ J : ℝ,0≤J ∧ ∀ (u F : ℝ→ℝ),ContDiff ℝ 2 u → (∀ x,HasDerivAt F (u x) x) →
    ∀ (c B C : ℝ),0<B → 0≤C → ∀ ψ : ℝ→ℝ,Continuous ψ →
    (∀ x∈Icc (c-B) (c+B),|ψ x|≤C) →
    ∀ (I : Finset ℤ) (ℓ w : ℤ→ℝ),
    (∀ i∈I,((Real.sqrt 2)^i)^2≤ℓ i ∧ ℓ i≤2*((Real.sqrt 2)^i)^2 ∧ 0<ℓ i ∧ ℓ i≤B) →
    (∀ i∈I,0≤w i) →
    let m := ∫ x in c-6*B..c+6*B,(u x)^2
    let V := fun i x => ψ x*(F (x+ℓ i)-F x)*((u (x+ℓ i))^2/2-(u x)^2/2)
    m≤16 → |∑ i∈I,w i*((∫ x in c-B..c+B,V i x)/Real.sqrt (ℓ i))|≤
      Real.sqrt (∑ i∈I,(w i)^2)*(16*C*J) := by
  obtain ⟨K,kp,weights⟩ := local_interaction_actual_weights
  let J := Real.sqrt (16*K)
  refine ⟨J,Real.sqrt_nonneg _,?_⟩
  intro u F su dF c B C bp cp ψ cψ cut I ℓ w bands wp m V mass
  have ab : c-B≤c+B := by linarith only [bp]
  have cF : Continuous F := continuous_iff_continuousAt.mpr (fun x => (dF x).continuousAt)
  obtain ⟨P,G,hp,p2,_⟩ := weights u F su dF c B bp I ℓ bands
  have pbound : (∑ i∈I,(P i)^2)≤J^2 := by
    dsimp [J]; rw [Real.sq_sqrt (by positivity)]; nlinarith only [p2,mul_le_mul_of_nonneg_left mass kp]
  have each (i : ℤ) (hi : i∈I) :
      |(∫ x in c-B..c+B,V i x)/Real.sqrt (ℓ i)|≤(16*C)*P i := by
    obtain ⟨_,_,li,lb⟩ := bands i hi
    have root := Real.sqrt_pos.mpr li
    have pi := (hp i hi).1
    let Z := fun x => (u x)^2+(u (x+ℓ i))^2
    have cz : Continuous Z := (su.continuous.pow 2).add ((su.continuous.comp (continuous_id.add continuous_const)).pow 2)
    have cv : Continuous (V i) := (cψ.mul ((cF.comp (continuous_id.add continuous_const)).sub cF)).mul
      ((((su.continuous.comp (continuous_id.add continuous_const)).pow 2).div_const 2).sub ((su.continuous.pow 2).div_const 2))
    have iz := local_shifted_nonnegative (fun x => (u x)^2) (su.continuous.pow 2) (fun x => sq_nonneg _) ab
      (by linarith only [bp] : c-6*B≤c-B) (by linarith only [bp] : c+B≤c+6*B)
      (by linarith only [bp,li] : c-6*B≤c-B+ℓ i) (by linarith only [bp,lb] : c+B+ℓ i≤c+6*B)
    change (∫ x in c-B..c+B,Z x)≤2*m at iz
    have point (x : ℝ) (hx : x∈Icc (c-B) (c+B)) : |V i x|/Real.sqrt (ℓ i)≤(C*P i/2)*Z x := by
      have inc := ((hp i hi).2.2 x hx).1
      have ent := abs_sub ((u (x+ℓ i))^2/2) ((u x)^2/2)
      rw [abs_of_nonneg (by positivity : 0≤(u (x+ℓ i))^2/2),abs_of_nonneg (by positivity : 0≤(u x)^2/2)] at ent
      dsimp only [V]; rw [abs_mul,abs_mul]
      calc
        _=|ψ x| *(|F (x+ℓ i)-F x|/Real.sqrt (ℓ i))* |(u (x+ℓ i))^2/2-(u x)^2/2| := by ring
        _≤C*P i*((u (x+ℓ i))^2/2+(u x)^2/2) := by gcongr; exact cut x hx
        _=_ := by dsimp [Z]; ring
    have M := intervalIntegral.integral_mono_on (μ:=volume) ab ((cv.abs.div_const _).intervalIntegrable _ _)
      ((cz.intervalIntegrable _ _).const_mul (C*P i/2)) point
    change (∫ x in c-B..c+B,|V i x|/Real.sqrt (ℓ i))≤(∫ x in c-B..c+B,(C*P i/2)*Z x) at M
    rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul] at M
    have A : |∫ x in c-B..c+B,V i x|≤∫ x in c-B..c+B,|V i x| := by
      simp only [intervalIntegral.integral_of_le ab]; exact abs_integral_le_integral_abs
    rw [abs_div,abs_of_pos root]
    apply (div_le_div_of_nonneg_right A root.le).trans (M.trans _)
    have g := mul_le_mul_of_nonneg_left (iz.trans (by linarith only [mass] : 2*m≤32)) (by positivity : 0≤C*P i/2)
    linarith only [g]
  have H := local_interaction_weight_sum I w P (Real.sqrt_nonneg _) pbound
  calc
    _≤∑ i∈I,|w i*((∫ x in c-B..c+B,V i x)/Real.sqrt (ℓ i))| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ i∈I,(16*C)*(w i*P i) := by
      apply Finset.sum_le_sum; intro i hi
      rw [abs_mul,abs_of_nonneg (wp i hi)]
      simpa only [mul_left_comm,mul_comm,mul_assoc] using mul_le_mul_of_nonneg_left (each i hi) (wp i hi)
    _≤_ := by rw [←Finset.mul_sum]; nlinarith only [mul_le_mul_of_nonneg_left H (by positivity : 0≤16*C)]
end KS.Stability
