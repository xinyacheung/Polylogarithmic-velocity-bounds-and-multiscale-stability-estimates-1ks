import KS.Stability.Localization.DissipationCore
import KS.Stability.FiniteIntervals.HLJointSlowJet
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
set_option maxHeartbeats 900000
/-- Uniform D_in bound on a genuine receiving solution. On a time slab
of length at most one, the only spacetime input is the outer cubic mass,
besides the standard uniform square mass of the same slab. -/
theorem local_dissipation_physical :
    ∃ C : ℝ, 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch x₀ r L a b M : ℝ), 1≤L → a≤b → b-a≤1 → 0≤M →
      (∀ t∈Icc a b,0<epoch+r^4*(L*t)) →
      let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
      let ν := (L^3)⁻¹
      let η := r^2/L
      η^2≤4*ν →
      (∀ t∈Icc a b,(∫ y in (-1:ℝ)..1,(U t y)^2)≤M) →
      ν*(∫ t in a..b,∫ y in (-(1/2):ℝ)..1/2,(iteratedDeriv 2 (U t) y)^2)≤
        C*(M+(∫ t in a..b,∫ y in (-1:ℝ)..1,|U t y|^3)) := by
  obtain ⟨K,k1,ck⟩ := finite_HL_energy_cutoff_bound
  let C := 32*(9220+K)
  refine ⟨C,by dsimp only [C]; linarith only [k1],?_⟩
  intro φ hφ p epoch x₀ r L a b M hL ab short hM pos U ν η budget mass
  have lp := zero_lt_one.trans_le hL
  have nv : 0<ν := inv_pos.mpr (pow_pos lp 3)
  have n1 : ν≤1 := (inv_le_one₀ (pow_pos lp 3)).mpr (one_le_pow₀ hL)
  have ep : 0≤η := div_nonneg (sq_nonneg r) lp.le
  let V := fun i : ℕ => fun t : ℝ => iteratedDeriv i (U t)
  have cj (i : ℕ) (hi : i≤4) : ContinuousOn (Function.uncurry (V i)) (Icc a b ×ˢ Icc (-1:ℝ) 1) :=
    (finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) pos i hi).congr (fun z _ => by cases z; rfl)
  have dx (i : ℕ) (hi : i<4) (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (_ : y∈Icc (-1:ℝ) 1) :
      HasDerivAt (V i t) (V (i+1) t y) y := by
    have hc := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (pos t ht)
    simpa only [V,iteratedDeriv_succ] using (hc.differentiable_iteratedDeriv i (by exact_mod_cast hi) y).hasDerivAt
  have dt (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (_ : y∈Icc (-1:ℝ) 1) :
      HasDerivAt (fun z => V 0 z y) (-(ν*V 4 t y)-η*V 2 t y-V 0 t y*V 1 t y) t := by
    simpa only [V,ν,η,iteratedDeriv_zero,iteratedDeriv_one,neg_mul] using
      hasDerivAt_finiteProtectedHLSlowVelocity_PDE φ hφ (p:=p) (x₀:=x₀) lp (pos t ht) y
  have P := local_dissipation_paid V ν η a b 4 K ab nv n1 ep budget (zero_le_one.trans k1) ck cj dx dt
  simp only [V,iteratedDeriv_zero] at P
  have core := local_dissipation_core ab (V 2) (cj 2 (by decide))
  have lhs := mul_le_mul_of_nonneg_left core nv.le
  let W := ∫ t in a..b,∫ y in (-1:ℝ)..1,|U t y|^3
  have wn : 0≤W := intervalIntegral.integral_nonneg ab (fun t _ => intervalIntegral.integral_nonneg (by norm_num) (fun y _ => pow_nonneg (abs_nonneg _) _))
  have cp : ContinuousOn (Function.uncurry (fun t y => (U t y)^2)) (Icc a b ×ˢ Icc (-1:ℝ) 1) := by
    apply ((cj 0 (by decide)).pow 2).congr
    intro z _; rcases z with ⟨t,y⟩
    simp only [Pi.pow_apply,Function.uncurry_apply_pair,V,iteratedDeriv_zero]
  have ti := local_box_time_integrable ab (by norm_num : (-1:ℝ)≤1) _ cp
  have total := intervalIntegral.integral_mono_on (μ:=volume) ab ti (intervalIntegrable_const (c:=M)) mass
  rw [intervalIntegral.integral_const,smul_eq_mul] at total
  have bound := total.trans ((mul_le_mul_of_nonneg_right short hM).trans_eq (one_mul M))
  have money := mul_le_mul_of_nonneg_left bound (show 0≤9216+(4:ℝ)+K/2 by linarith only [k1])
  have initial := mul_le_mul_of_nonneg_left (mass a ⟨le_rfl,ab⟩) (show 0≤K/2 by linarith only [k1])
  change ν*(∫ t in a..b,∫ y in (-(1/2):ℝ)..1/2,(V 2 t y)^2)≤C*(M+W)
  dsimp only [C]
  change _≤_+_+K/3*W at P
  nlinarith only [lhs,P,money,initial,mul_nonneg (zero_le_one.trans k1) wn,wn]
end KS.Stability