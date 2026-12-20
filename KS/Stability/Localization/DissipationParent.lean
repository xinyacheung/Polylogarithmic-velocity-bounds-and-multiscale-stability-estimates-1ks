import KS.Stability.Localization.DissipationNaturalCentered
import KS.Stability.Localization.InteractionFixedCover
import KS.Stability.FiniteIntervals.HLJointSlowJet
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Fixed radius-B true parent windows give the dissipation on the full
radius B receiver. Exactly two old mass/cubic windows pay the doubled
interval, and both use the same old time history. -/
theorem local_dissipation_parent :
    ∃ C : ℝ,1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch x₀ r a b c B K : ℝ),
    a≤b → 1≤B → b-a≤B^(3/2:ℝ) → r^2*(2*B)^(3/4:ℝ)≤1 → 0≤K →
    (∀ t∈Icc a b,0<epoch+r^4*t) →
    let u := physicalKSNormalizedVelocity φ hφ p epoch x₀ r
    (∀ t∈Icc a b,∀ z,|z-c|≤B → (∫ x in z-B..z+B,(u t x)^2)≤1) →
    (∀ z,|z-c|≤B → B⁻¹*(∫ t in a..b,∫ x in z-B..z+B,|u t x|^3)≤K) →
    (∫ t in a..b,∫ x in c-B..c+B,(deriv (deriv (u t)) x)^2)≤C*(1+K) := by
  obtain ⟨C,c1,old⟩ := local_dissipation_natural_centered
  refine ⟨2*C,by linarith only [c1],?_⟩
  intro φ hφ p epoch x₀ r a b c B K ab hb hist anti kp pos u mass cubic
  have bp := zero_lt_one.trans_le hb
  let center := fun i : ℕ => c-(2:ℝ)*B+(2*(i:ℝ)+1)*B
  have loc (i : ℕ) (hi : i<2) : |center i-c|≤B := by
    interval_cases i <;> dsimp only [center] <;> push_cast <;> apply abs_le.mpr <;> constructor <;> nlinarith only [bp]
  have tmp (t : ℝ) (ht : t∈Icc a b) : Continuous (u t) := (physicalKSNormalizedVelocity_space_smooth φ hφ (pos t ht)).continuous
  have moments (t : ℝ) (ht : t∈Icc a b) : (∫ x in c-2*B..c+2*B,(u t x)^2)≤2 := by
    have H := local_fixed_cover (c:=c) (B:=B) 2 (fun x => (u t x)^2) ((tmp t ht).pow 2)
    norm_num only [Nat.cast_ofNat] at H
    apply H.le.trans
    have each (i : ℕ) (hi : i∈Finset.range 2) := mass t ht (center i) (loc i (Finset.mem_range.mp hi))
    exact (Finset.sum_le_sum each).trans (by norm_num)
  let k := fun t x => |u t x|^3
  have ck (l h : ℝ) : ContinuousOn (Function.uncurry k) (Icc a b ×ˢ Icc l h) := by
    have H := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (L:=1) (r:=r) (l:=l) (h:=h)
      (fun t ht => by simpa only [one_mul] using pos t ht) 0 (by decide)
    have c0 : ContinuousOn (fun z : ℝ×ℝ => u z.1 z.2) (Icc a b ×ˢ Icc l h) := by
      simpa only [u,finiteProtectedHLSlowVelocity,one_mul,iteratedDeriv_zero] using H
    apply (c0.abs.pow 3).congr
    intro z _; rfl
  have wide := local_fixed_cover_spacetime (c:=c) bp ab 2 k (fun t ht => (tmp t ht).abs.pow 3) ck (M:=B*K) (fun i hi => by
    have H := mul_le_mul_of_nonneg_left (cubic (center i) (loc i hi)) bp.le
    rwa [←mul_assoc,mul_inv_cancel₀ bp.ne',one_mul] at H)
  norm_num only [Nat.cast_ofNat] at wide
  have Kpaid : (2*B)⁻¹*(∫ t in a..b,∫ x in c-2*B..c+2*B,k t x)≤K :=
    (mul_le_mul_of_nonneg_left wide (by positivity : 0≤(2*B)⁻¹)).trans_eq (by field_simp [bp.ne'])
  have short := hist.trans (Real.rpow_le_rpow bp.le (by linarith only [bp] : B≤2*B) (by norm_num : (0:ℝ)≤3/2))
  have ap : 0≤r^2*(2*B)^(3/4:ℝ) := by positivity
  have P := old φ hφ p epoch x₀ r c (2*B) a b 2 (by linarith only [hb]) ab short (by norm_num) pos
    (by nlinarith only [mul_le_mul anti anti ap zero_le_one]) moments
  rw [show (2*B)/2=B by ring] at P
  have nc := zero_le_one.trans c1
  apply P.trans
  nlinarith only [mul_le_mul_of_nonneg_left Kpaid nc,mul_nonneg nc kp]
end KS.Stability
