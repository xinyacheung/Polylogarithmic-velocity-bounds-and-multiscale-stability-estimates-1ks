import KS.Stability.Reverse.JointNormalizedShapeJetIdentity
open Set
namespace KS.Stability

/-- Differentiate the normalized frozen fourth-order wave equation
twice. The sixth derivative inherits the exponential tail. -/
theorem separated_scale_receiver_frozen_sixth (Φ : ℝ→ℝ) (cf : ContDiff ℝ 6 Φ)
    (ode : ∀ x,iteratedDeriv 4 Φ x+Φ x*deriv Φ x=0)
    (cap : ∀ x,|Φ x|≤31/25)
    (tail : ∀ x,∀ (i:ℕ),1 ≤ i → i ≤ 4 → |iteratedDeriv i Φ x|≤100*Real.exp (-(|x|/3))) :
    ∀ x,iteratedDeriv 6 Φ x= -(3*deriv Φ x*iteratedDeriv 2 Φ x+Φ x*iteratedDeriv 3 Φ x) ∧
      |iteratedDeriv 6 Φ x|≤30124*Real.exp (-(|x|/3)) ∧ |iteratedDeriv 6 Φ x|≤30124 := by
  let J:=fun i=>iteratedDeriv i Φ
  have dj (i : ℕ) (hi : i < 6) (x : ℝ) : HasDerivAt (J i) (J (i+1) x) x:=by
    simpa only [J,iteratedDeriv_succ] using (cf.differentiable_iteratedDeriv i (by exact_mod_cast hi) x).hasDerivAt
  have df (x : ℝ) : HasDerivAt Φ (J 1 x) x:=by simpa only [J,iteratedDeriv_zero] using dj 0 (by decide) x
  have id4 : J 4=fun x=> -(Φ x*J 1 x):=by
    funext x;dsimp only [J];rw [iteratedDeriv_one];linarith only [ode x]
  have id5 : J 5=fun x=> -(J 1 x*J 1 x+Φ x*J 2 x):=by
    funext x
    calc J 5 x = deriv (J 4) x := (dj 4 (by decide) x).deriv.symm
         _ = _ := by rw [id4];exact ((df x).mul (dj 1 (by decide) x)).neg.deriv
  intro x
  have d6 := ((((dj 1 (by decide) x).mul (dj 1 (by decide) x)).add ((df x).mul (dj 2 (by decide) x))).neg).deriv
  have id6 : J 6 x= -(3*J 1 x*J 2 x+Φ x*J 3 x):=by
    calc J 6 x = deriv (J 5) x := (dj 5 (by decide) x).deriv.symm
         _ = _ := by rw [id5];convert d6 using 1; ring
  let w:=Real.exp (-(|x|/3))
  have wp : 0≤w:=(Real.exp_pos _).le
  have w1 : w≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (abs_nonneg _) (by norm_num)))
  have raw (i : ℕ) (a : 1 ≤ i) (b : i ≤ 4) : |J i x|≤100*w:=tail x i a b
  have cap1 : |J 1 x|≤100:=by linarith only [raw 1 (by decide) (by decide),w1]
  have price : |J 6 x|≤30124*w:=by
    rw [id6,abs_neg]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    have a:=mul_le_mul cap1 (raw 2 (by decide) (by decide)) (abs_nonneg _) (by norm_num : (0:ℝ)≤100)
    have b:=mul_le_mul (cap x) (raw 3 (by decide) (by decide)) (abs_nonneg _) (by norm_num : (0:ℝ)≤31/25)
    nlinarith only [a,b]
  refine ⟨?_,price,price.trans (by linarith only [w1])⟩
  simpa only [J,iteratedDeriv_one] using id6

end KS.Stability
