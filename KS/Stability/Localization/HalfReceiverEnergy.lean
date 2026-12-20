import KS.Stability.Localization.HalfReceiverTransfer
import KS.Stability.Localization.FourthBandRadius
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Moving from the strong half-receiver to the standard entropy chart
uses the real curvature of the same solution. At most four times the
parent spacetime energy is spent. -/
theorem local_half_receiver_energy (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b : ℝ) (ab : a≤b) (lp : 0<L)
    (pos : ∀ t∈Icc a b,0<epoch+r^4*(L*t)) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let V := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r (L/2)
    let e := fun t x => (U t x)^2+(L^3)⁻¹*(iteratedDeriv 2 (U t) x)^2
    let g := fun t x => (V t x)^2+((L/2)^3)⁻¹*(iteratedDeriv 2 (V t) x)^2
    (∫ t in 2*a..2*b,∫ x in (-1:ℝ)..1,g t x)≤4*(∫ t in a..b,∫ x in (-1:ℝ)..1,e t x) := by
  intro U V e g
  let f := fun t x : ℝ => (U t x)^2+((L^3)⁻¹/2)*(iteratedDeriv 2 (U t) x)^2
  have B : 2*a≤2*b := by linarith
  have ident (t : ℝ) (ht : t∈Icc (2*a) (2*b)) (x : ℝ) : g t x=f ((1/2)*t) ((1/2)*x) := by
    have tm : (1/2)*t∈Icc a b := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    have cs := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (pos _ tm)
    have vE : V t=fun y => U ((1/2)*t) ((1/2)*y) := funext fun y => (local_half_receiver_physical φ hφ p epoch x₀ r L t y).1
    dsimp only [g,f]; rw [vE,iteratedDeriv_comp_const_mul (cs.of_le (by norm_num : (2:ℕ∞ω)≤4))]
    ring
  have eq : (∫ t in 2*a..2*b,∫ x in (-1:ℝ)..1,g t x)=4*(∫ t in a..b,∫ x in (-(1/2):ℝ)..1/2,f t x) := by
    apply Eq.trans (intervalIntegral.integral_congr (fun t ht => intervalIntegral.integral_congr
      (fun x _ => ident t (by rwa [uIcc_of_le B] at ht) x)))
    change (∫ t in 2*a..2*b,∫ x in (-1:ℝ)..1,f ((1/2)*t) ((1/2)*x))=_
    have space (t : ℝ) : (∫ x in (-1:ℝ)..1,f t ((1/2)*x))=2*(∫ x in (-(1/2):ℝ)..1/2,f t x) := by
      rw [intervalIntegral.integral_comp_mul_left (f t) (by norm_num : (1/2:ℝ)≠0)]; norm_num [smul_eq_mul]
    simp_rw [space]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left (fun t => ∫ x in (-(1/2):ℝ)..1/2,f t x) (by norm_num : (1/2:ℝ)≠0)]
    norm_num [smul_eq_mul,←mul_assoc]
  have lr : (-1:ℝ)≤1 := by norm_num
  have small : (-(1/2):ℝ)≤1/2 := by norm_num
  have J (i : ℕ) (hi : i≤4) := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) pos i hi
  have C : ContinuousOn (Function.uncurry U) (Icc a b ×ˢ Icc (-1:ℝ) 1) := by simpa only [Function.uncurry_def,U,iteratedDeriv_zero] using J 0 (by decide)
  have D := J 2 (by decide)
  have ce : ContinuousOn (Function.uncurry e) (Icc a b ×ˢ Icc (-1:ℝ) 1) := (C.pow 2).add (continuousOn_const.mul (D.pow 2))
  have cf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc (-1:ℝ) 1) := (C.pow 2).add (continuousOn_const.mul (D.pow 2))
  have sub : Icc (-(1/2):ℝ) (1/2)⊆Icc (-1:ℝ) 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  rw [eq]; apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply intervalIntegral.integral_mono_on ab (local_box_time_integrable ab small f (cf.mono (prod_mono Subset.rfl sub))) (local_box_time_integrable ab lr e ce)
  intro t ht
  have D0 : 0≤(L^3)⁻¹ := by positivity
  have Fi := (finite_HL_rectangle_integrals ab small f (cf.mono (prod_mono Subset.rfl sub))).2.2.1 t ht
  have Ei := (finite_HL_rectangle_integrals ab lr e ce).2.2.1 t ht
  have Ei' := (finite_HL_rectangle_integrals ab small e (ce.mono (prod_mono Subset.rfl sub))).2.2.1 t ht
  apply (intervalIntegral.integral_mono_on small Fi Ei' (fun y _ => by dsimp [f,e]; nlinarith only [mul_nonneg D0 (sq_nonneg (iteratedDeriv 2 (U t) y))])).trans
  exact intervalIntegral.integral_mono_interval (by norm_num) small (by norm_num) (Eventually.of_forall fun y => add_nonneg (sq_nonneg _) (mul_nonneg D0 (sq_nonneg _))) Ei
end KS.Stability