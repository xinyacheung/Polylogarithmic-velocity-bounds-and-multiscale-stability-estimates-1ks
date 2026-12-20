import KS.Stability.Localization.InteractionActualWeights
import KS.Stability.Localization.InteractionOuterJets
open Set MeasureTheory
namespace KS.Stability
/-- Uniform local slice profile after inserting the true dyadic and
interpolation results. No first derivative is taken as independent data. -/
theorem local_interaction_slice_profile :
    ∃ J A : ℝ,0≤J ∧ 0≤A ∧ ∀ (u F : ℝ→ℝ),ContDiff ℝ 2 u → (∀ x,HasDerivAt F (u x) x) →
    ∀ (c B : ℝ),0<B → ∀ (s : Finset ℤ) (ℓ : ℤ→ℝ),
    (∀ i∈s,((Real.sqrt 2)^i)^2≤ℓ i ∧ ℓ i≤2*((Real.sqrt 2)^i)^2 ∧ 0<ℓ i ∧ ℓ i≤B) →
    let m := ∫ x in c-6*B..c+6*B,(u x)^2
    let d := ∫ x in c-6*B..c+6*B,(deriv (deriv u) x)^2
    let M := fun (f : ℝ→ℝ) => ∫ x in c-2*B..c+2*B,(f x)^2
    m≤16 → ∃ P G : ℤ→ℝ,∃ H : ℝ,0≤H ∧ H^2≤A*(Real.sqrt d+(B⁻¹)^2) ∧
      Real.sqrt (M u)≤4 ∧ Real.sqrt (M (deriv u))≤H ∧ Real.sqrt (M (deriv (deriv u)))≤Real.sqrt d ∧
      (∀ i∈s,0≤P i ∧ 0≤G i ∧ ∀ x∈Icc (c-B) (c+B),
        |F (x+ℓ i)-F x|/Real.sqrt (ℓ i)≤P i ∧ |u (x+ℓ i)-u x|/Real.sqrt (ℓ i)≤G i) ∧
      (∑ i∈s,(P i)^2)≤J^2 ∧ (∑ i∈s,(G i)^2)≤(J*H)^2 := by
  obtain ⟨C,c0,weights⟩ := local_interaction_actual_weights
  obtain ⟨K,k0,jets⟩ := local_interaction_outer_jets
  let J := 4*(1+Real.sqrt C)
  let A := 4+2*K
  have jp : 0≤J := by dsimp [J]; positivity
  have ap : 0≤A := by dsimp [A]; positivity
  have jbig : 16*C≤J^2 := by dsimp [J]; nlinarith only [Real.sq_sqrt c0,Real.sqrt_nonneg C]
  refine ⟨J,A,jp,ap,?_⟩
  intro u F su dF c B bp s ℓ bands m d M m16
  obtain ⟨P,G,caps,p2,g2⟩ := weights u F su dF c B bp s ℓ bands
  obtain ⟨mraw,graw,draw⟩ := jets u su c B bp
  change M u≤m at mraw
  change M (deriv u)≤Real.sqrt m*Real.sqrt d+(K/(2*B)^2/2)*m at graw
  change M (deriv (deriv u))≤d at draw
  have m4 : Real.sqrt m≤4 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by nlinarith only [m16]⟩
  have mm : 0≤m := intervalIntegral.integral_nonneg (by linarith only [bp]) (fun x _ => sq_nonneg _)
  have ss := Real.sqrt_nonneg d
  let H := Real.sqrt (A*(Real.sqrt d+(B⁻¹)^2))
  have square : H^2=A*(Real.sqrt d+(B⁻¹)^2) := Real.sq_sqrt (by positivity)
  have frac : m/(2*B)^2≤4*(B⁻¹)^2 := by
    have eq : m/(2*B)^2=(m/4)*(B⁻¹)^2 := by field_simp [bp.ne']; ring
    rw [eq]; exact mul_le_mul_of_nonneg_right (by linarith only [m16]) (sq_nonneg _)
  have height : M (deriv u)≤H^2 := by
    have eq : (K/(2*B)^2/2)*m=(K/2)*(m/(2*B)^2) := by ring
    rw [eq] at graw; rw [square]; dsimp only [A]
    nlinarith only [graw,mul_le_mul_of_nonneg_right m4 ss,mul_le_mul_of_nonneg_left frac (show 0≤K/2 by positivity),
      mul_nonneg k0 ss,sq_nonneg B⁻¹]
  have small : Real.sqrt m*Real.sqrt d+m/(2*B)^2≤H^2 := by
    rw [square]; dsimp only [A]
    nlinarith only [frac,mul_le_mul_of_nonneg_right m4 ss,mul_nonneg k0 ss,mul_nonneg k0 (sq_nonneg B⁻¹)]
  refine ⟨P,G,H,Real.sqrt_nonneg _,square.le,(Real.sqrt_le_sqrt mraw).trans m4,
    (Real.sqrt_le_iff).mpr ⟨Real.sqrt_nonneg _,height⟩,Real.sqrt_le_sqrt draw,caps,?_,?_⟩
  · exact p2.trans ((mul_le_mul_of_nonneg_left m16 c0).trans (by nlinarith only [jbig]))
  · rw [mul_pow]; exact g2.trans (mul_le_mul (by nlinarith only [jbig,c0]) small
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ss) (div_nonneg mm (sq_nonneg _))) (sq_nonneg J))
end KS.Stability
