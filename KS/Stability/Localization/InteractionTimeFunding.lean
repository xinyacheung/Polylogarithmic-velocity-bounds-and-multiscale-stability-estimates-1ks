import KS.Stability.Localization.InteractionActualSlice
import KS.Stability.Localization.InteractionEndpoint
import KS.Stability.Localization.InteractionCollect
open Set MeasureTheory
namespace KS.Stability
/-- Fixed physical interval, fixed one representative per band, and
independent endpoints. The exact reduced balance is consumed once. -/
theorem local_interaction_time_funding :
    ∃ C₁ C₂ : ℝ,0≤C₁ ∧ 0≤C₂ ∧ ∀ (u F : ℝ→ℝ→ℝ) (a b c B ε C : ℝ),
    a≤b → 0<B → 0≤ε → 0≤C →
    (∀ t∈Icc a b,ContDiff ℝ 4 (u t)) → (∀ t∈Icc a b,∀ x,HasDerivAt (F t) (u t x) x) →
    ∀ (ψ ψ' ψ'' : ℝ→ℝ),Continuous ψ → Continuous ψ' → Continuous ψ'' →
    (∀ x∈Icc (c-B) (c+B), |ψ x|≤C ∧ |ψ' x|≤C*B⁻¹ ∧ |ψ'' x|≤C*(B⁻¹)^2) →
    ∀ (I : Finset ℤ) (ℓ : ℤ→ℝ),
    (∀ i∈I,((Real.sqrt 2)^i)^2≤ℓ i ∧ ℓ i≤2*((Real.sqrt 2)^i)^2 ∧ 0<ℓ i ∧ ℓ i≤B) →
    let m := fun t => ∫ x in c-6*B..c+6*B,(u t x)^2
    let d := fun t => ∫ x in c-6*B..c+6*B,(deriv (deriv (u t)) x)^2
    let K := fun t => ∫ x in c-2*B..c+2*B,|u t x|^3
    let E := fun i t => (∫ x in c-B..c+B,ψ x*(F t (x+ℓ i)-F t x)*((u t (x+ℓ i))^2/2-(u t x)^2/2))/Real.sqrt (ℓ i)
    let R := fun i t => (∫ x in c-B..c+B,localInteractionRemainder 1 ε (ψ x) (ψ' x) (ψ'' x)
      (F t (x+ℓ i)-F t x) (fun j => iteratedDeriv j (u t) x) (fun j => iteratedDeriv j (u t) (x+ℓ i)))/Real.sqrt (ℓ i)
    (∀ t∈Icc a b,m t≤16) → IntervalIntegrable d volume a b → IntervalIntegrable K volume a b →
    (∀ i∈I,IntervalIntegrable (R i) volume a b) → ∀ Q : ℤ→ℝ,(∀ i∈I,0≤Q i) →
    (∀ i∈I,Q i/12=E i b-E i a-∫ t in a..b,R i t) →
    (∑ i∈I,(Q i)^2)≤(12*(C₁*C+C₂*C*((∫ t in a..b,d t)+(b-a)*((B⁻¹)^4+ε^2)+B⁻¹*(∫ t in a..b,K t))))^2 := by
  obtain ⟨J,A,jp,ap,slice⟩ := local_interaction_actual_slice
  obtain ⟨L,lp,endpoint⟩ := local_interaction_endpoint
  let V := 32*(10+10*A)
  have vp : 1≤V := by dsimp [V]; linarith
  refine ⟨32*L,J*V,by positivity,mul_nonneg jp (zero_le_one.trans vp),?_⟩
  intro u F a b c B ε C ab bp ep cp su dF ψ ψ' ψ'' cψ cψ' cψ'' cut I ℓ bands m d K E R mass id' ik ir Q qp eq
  let Y := (B⁻¹)^4+ε^2
  let P := fun t => (C*J)*(V*(d t+Y)+B⁻¹*K t)
  have yp : 0≤Y := add_nonneg (by positivity) (sq_nonneg _)
  have dn (t : ℝ) : 0≤d t := intervalIntegral.integral_nonneg (by linarith only [bp]) (fun x _ => sq_nonneg _)
  have kn (t : ℝ) : 0≤K t := intervalIntegral.integral_nonneg (by linarith only [bp]) (fun x _ => pow_nonneg (abs_nonneg _) _)
  have iv : IntervalIntegrable (fun t => d t+Y) volume a b := id'.add intervalIntegrable_const
  have ip : IntervalIntegrable P volume a b := (((iv.const_mul V).add (ik.const_mul B⁻¹)).const_mul (C*J))
  have ppos (t : ℝ) (_ : t∈Icc a b) : 0≤P t :=
    mul_nonneg (mul_nonneg cp jp) (add_nonneg (mul_nonneg (zero_le_one.trans vp) (add_nonneg (dn t) yp)) (mul_nonneg (inv_nonneg.mpr bp.le) (kn t)))
  have ends (w : ℤ→ℝ) (wp : ∀ i∈I,0≤w i) :
      (∑ i∈I,w i*(E i b-E i a))≤(32*L*C)*Real.sqrt (∑ i∈I,(w i)^2) := by
    have H (t : ℝ) (ht : t∈Icc a b) : |∑ i∈I,w i*E i t|≤Real.sqrt (∑ i∈I,(w i)^2)*(16*C*L) :=
      endpoint (u t) (F t) ((su t ht).of_le (by norm_num)) (dF t ht) c B C bp cp ψ cψ (fun x hx => (cut x hx).1) I ℓ w bands wp (mass t ht)
    simp only [mul_sub,Finset.sum_sub_distrib]
    nlinarith only [(le_abs_self _).trans (H b ⟨ab,le_rfl⟩),(neg_le_abs _).trans (H a ⟨le_rfl,ab⟩)]
  have bulk (t : ℝ) (ht : t∈Icc a b) (w : ℤ→ℝ) (wp : ∀ i∈I,0≤w i) :
      -(∑ i∈I,w i*R i t)≤Real.sqrt (∑ i∈I,(w i)^2)*P t := by
    apply (neg_le_abs _).trans
    have H := slice (u t) (F t) (su t ht) (dF t ht) c B ε C bp ep cp ψ ψ' ψ'' cψ cψ' cψ'' cut I ℓ w bands wp (mass t ht)
    simpa only [P,V,Y,R,d,K,mul_assoc,add_assoc] using H
  have h := local_interaction_collect I ab (by positivity : 0≤32*L*C) Q (E · a) (E · b) R P qp ip ppos ir eq ends bulk
  have kpos := intervalIntegral.integral_nonneg (μ:=volume) ab (fun t _ => kn t)
  have integral : (∫ t in a..b,P t)≤J*V*C*((∫ t in a..b,d t)+(b-a)*Y+B⁻¹*(∫ t in a..b,K t)) := by
    dsimp only [P]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (iv.const_mul V) (ik.const_mul B⁻¹),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_add id' intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul]
    have ge := mul_le_mul_of_nonneg_right vp (mul_nonneg (inv_nonneg.mpr bp.le) kpos)
    nlinarith only [mul_le_mul_of_nonneg_left ge (mul_nonneg cp jp)]
  have pi : 0≤∫ t in a..b,P t := intervalIntegral.integral_nonneg ab ppos
  apply h.trans
  apply pow_le_pow_left₀ (by positivity)
  linarith only [integral]
end KS.Stability