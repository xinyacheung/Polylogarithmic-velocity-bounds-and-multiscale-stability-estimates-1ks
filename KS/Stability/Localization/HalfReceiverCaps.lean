import KS.Stability.Localization.HalfReceiverEnergy
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Both bulk caps of the strong Burgers limit are supplied from a
single physical dissipative budget on the original larger receiver. -/
theorem local_half_receiver_caps (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b A : ℝ) (ab : a≤b) (short : b-a≤1) (lp : 0<L)
    (pos : ∀ t∈Icc a b,0<epoch+r^4*(L*t)) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let V := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r (L/2)
    let e := fun t x => (U t x)^2+(L^3)⁻¹*(iteratedDeriv 2 (U t) x)^2
    let g := fun t x => (V t x)^2+((L/2)^3)⁻¹*(iteratedDeriv 2 (V t) x)^2
    (∫ t in a..b,∫ x in (-1:ℝ)..1,e t x)≤A →
    (∫ t in 2*a..2*b,∫ x in (-1:ℝ)..1,1+(V t x)^2)≤4+4*A ∧
    (∫ t in 2*a..2*b,∫ x in (-1:ℝ)..1,g t x)≤4+4*A := by
  intro U V e g E
  have B := local_half_receiver_energy φ hφ p epoch x₀ r L a b ab lp pos
  change (∫ t in 2*a..2*b,∫ x in (-1:ℝ)..1,g t x)≤4*(∫ t in a..b,∫ x in (-1:ℝ)..1,e t x) at B
  have bd := B.trans (mul_le_mul_of_nonneg_left E (by norm_num : (0:ℝ)≤4))
  refine ⟨?_,by linarith only [bd]⟩
  have tt : 2*a≤2*b := by linarith
  have lr : (-1:ℝ)≤1 := by norm_num
  have p' (t : ℝ) (ht : t∈Icc (2*a) (2*b)) : 0<epoch+r^4*((L/2)*t) := by
    rw [show (L/2)*t=L*((1/2)*t) by ring]
    exact pos _ ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  let S := Icc (2*a) (2*b) ×ˢ Icc (-1:ℝ) 1
  have J (i : ℕ) (hi : i≤4) := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) p' i hi
  have C : ContinuousOn (Function.uncurry V) S := by simpa only [V,Function.uncurry_def,iteratedDeriv_zero] using J 0 (by decide)
  have cg : ContinuousOn (Function.uncurry g) S := (C.pow 2).add (continuousOn_const.mul ((J 2 (by decide)).pow 2))
  have gI := local_box_time_integrable tt lr g cg
  have cc : ContinuousOn (Function.uncurry (fun t x => 1+(V t x)^2)) S := (continuousOn_const (c:=(1:ℝ))).add (C.pow 2)
  have sI := local_box_time_integrable tt lr (fun t x => 1+(V t x)^2) cc
  have gl := (finite_HL_rectangle_integrals tt lr g cg).2.2.1
  have vl := (finite_HL_rectangle_integrals tt lr (fun t x => 1+(V t x)^2) cc).2.2.1
  have total : (∫ t in 2*a..2*b,∫ x in (-1:ℝ)..1,1+(V t x)^2)≤∫ t in 2*a..2*b,2+∫ x in (-1:ℝ)..1,g t x := by
    apply intervalIntegral.integral_mono_on tt sI (intervalIntegrable_const.add gI)
    intro t ht
    have q := intervalIntegral.integral_mono_on (μ:=volume) lr (vl t ht) (intervalIntegrable_const.add (gl t ht))
      (fun x _ => by
        change 1+(V t x)^2≤1+((V t x)^2+((L/2)^3)⁻¹*(iteratedDeriv 2 (V t) x)^2)
        have extra : 0≤((L/2)^3)⁻¹*(iteratedDeriv 2 (V t) x)^2 := by positivity
        linarith only [extra])
    rw [intervalIntegral.integral_add intervalIntegrable_const (gl t ht),intervalIntegral.integral_const,smul_eq_mul] at q
    linarith only [q]
  rw [intervalIntegral.integral_add intervalIntegrable_const gI,intervalIntegral.integral_const,smul_eq_mul] at total
  linarith only [total,bd,short]
end KS.Stability