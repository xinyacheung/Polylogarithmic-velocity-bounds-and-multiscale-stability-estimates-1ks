import KS.Stability.Localization.RealCollarCompactness
open Set MeasureTheory SchwartzMap Filter
open scoped ENNReal NNReal ContDiff Topology
namespace KS.Stability
attribute [local irreducible] finiteProtectedHLSlowVelocity physicalKSNormalizedVelocity
set_option maxHeartbeats 400000
/-- All four physical inputs to the terminal contact argument come from the same parent collar: the actual grace time, mass, bending and fourth increments. -/
theorem local_real_collar_contact_inputs :
    ∃ C M : ℝ,1≤C ∧ 1≤M ∧ ∀ (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
      (p epoch x₀ ρ B A : ℕ → ℝ) (a b : ℝ),a≤b → b-a≤1 →
      (∀ n,Real.exp 1≤B n) → (∀ n,1≤A n) → (∀ n,(ρ n)^2*(2*B n)^(3/4:ℝ)≤1) →
      let T := fun n => (B n)^(3/2:ℝ)
      let W := fun n => C*B n*(1+Real.log (2+A n+B n))
      let u := fun n => physicalKSNormalizedVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (ρ n)
      let w := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n)
        (ρ n*(B n)^(1/6:ℝ)) ((B n)^(5/6:ℝ))
      (∀ n t,t∈Icc (T n*a) (T n*b) → 0<epoch n+(ρ n)^4*t) →
      (∀ n t,t∈Icc (T n*a) (T n*b) → ∀ z,|z|≤W n → (∫ x in z-B n..z+B n,(u n t x)^2)≤1) →
      (∀ n t,t∈Icc (T n*a) (T n*b) → ∀ x,|x|≤W n → |u n t x|≤A n ∧ |deriv (deriv (u n t)) x|≤A n) →
      let R := fun n => ρ n*(B n)^(1/6:ℝ)
      let L := fun n => (B n)^(5/6:ℝ)
      (∀ n,0<L n) ∧ (∀ n t,t∈Icc a b → 0<epoch n+(R n)^4*(L n*t)) ∧
      (∀ n,|((L n)^3)⁻¹|≤1) ∧ (∀ n,|(R n)^2/L n|≤1) ∧
      (∀ n t,t∈Icc a b → (∫ x in (-1:ℝ)..1,(w n t x)^2)≤1) ∧
      (∀ n,(B n)^(-(5/2):ℝ)*(∫ t in a..b,∫ x in (-1:ℝ)..1,(iteratedDeriv 2 (w n t) x)^2)≤M) ∧
      (∀ ε : ℝ,0<ε → ∃ l : ℝ,0<l ∧ 2*l<1/2 ∧ ∀ᶠ n in atTop,∀ h∈Icc l (2*l),
        (∫ t in a..b,∫ x in (-(1/2):ℝ)..1/2,(w n t (x+h)-w n t x)^4)≤ε^4/2) := by
  obtain ⟨C,M,hC,hM,rule⟩ := local_interaction_hyperbolic_compact
  refine ⟨C,M,hC,hM,?_⟩
  intro φ realφ p epoch x₀ ρ B A a b ab short large cap anti T W u w old balls jets R L
  have b1 (n : ℕ) : 1≤B n := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans (large n)
  have bp (n : ℕ) := zero_lt_one.trans_le (b1 n)
  have lp (n : ℕ) : 0<L n := Real.rpow_pos_of_pos (bp n) _
  have fee (n : ℕ) := local_hyperbolic_actual_scale (ρ:=ρ n) (bp n)
  have pos (n : ℕ) (t : ℝ) (ht : t∈Icc a b) : 0<epoch n+(R n)^4*(L n*t) := by
    have H := (fee n).2.2.1
    change (R n)^4*L n=(ρ n)^4*T n at H
    rw [←mul_assoc,H,mul_assoc]
    exact old n _ ⟨mul_le_mul_of_nonneg_left ht.1 (Real.rpow_nonneg (bp n).le _),mul_le_mul_of_nonneg_left ht.2 (Real.rpow_nonneg (bp n).le _)⟩
  have row (n : ℕ) := rule (φ n) (realφ n) (p n) (epoch n) (x₀ n) (ρ n) a b (B n) (A n) 0
    ab short (b1 n) (cap n) le_rfl (by simpa only [zero_add] using large n) (anti n) (old n) (balls n) (jets n) 0 (by norm_num)
  have sqr (n : ℕ) := (row n).1
  have shift (n : ℕ) := (row n).2.2.2
  simp only [zero_sub,zero_add] at sqr shift
  have nu (n : ℕ) : |((L n)^3)⁻¹|≤1 := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos (lp n) 3)),inv_le_one₀ (pow_pos (lp n) 3)]
    exact one_le_pow₀ (Real.one_le_rpow (b1 n) (by norm_num : (0:ℝ)≤5/6))
  have eta (n : ℕ) : |(R n)^2/L n|≤1 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (lp n).le),(fee n).2.2.2.2.1]
    have big : 1≤(2*B n)^(3/4:ℝ) := Real.one_le_rpow (by linarith only [b1 n]) (by norm_num)
    have H := mul_le_mul_of_nonneg_left big (sq_nonneg (ρ n))
    rw [mul_one] at H
    have cost : (B n)^(-(1/2:ℝ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos (b1 n) (by norm_num)
    exact (mul_le_mul (H.trans (anti n)) cost (Real.rpow_nonneg (bp n).le _) zero_le_one).trans_eq (one_mul 1)
  refine ⟨lp,pos,nu,eta,sqr,fun n => ?_,?_⟩
  · simpa only [zero_sub,zero_add] using (row n).2.1
  intro ε hp
  obtain ⟨l,hl,small,win⟩ := local_fourth_band_radius M ε (zero_le_one.trans hM) hp
  refine ⟨l,hl,small,Eventually.of_forall ?_⟩
  intro n h hh
  have cu (c d : ℝ) : ContinuousOn (Function.uncurry (w n)) (Icc a b ×ˢ Icc c d) := by
    simpa only [Function.uncurry_def,iteratedDeriv_zero] using finite_HL_joint_slow_jet (φ n) (realφ n)
      (p:=p n) (x₀:=x₀ n) (l:=c) (h:=d) (pos n) 0 (by decide)
  have cv : ContinuousOn (Function.uncurry (fun t x => w n t (x+h))) (Icc a b ×ˢ Icc (-1:ℝ) 1) :=
    (cu (-1+h) (1+h)).comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
      (fun z hz => ⟨hz.1,add_le_add hz.2.1 (le_refl h),add_le_add hz.2.2 (le_refl h)⟩)
  exact (local_fourth_core_bound _ _ _ _ ab (cu _ _) cv).trans ((shift n h (win h hh).1).trans (win h hh).2)
end KS.Stability

