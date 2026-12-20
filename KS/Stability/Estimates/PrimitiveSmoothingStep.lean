import KS.Stability.Estimates.QuarterKernelPair
import KS.Stability.Estimates.PrimitiveSmoothingDuhamel
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- Absorb the mixed mild term on a time interval chosen from velocity
alone. The initial slope may have arbitrarily large L² norm. -/
theorem primitive_smoothing_step (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P) (M : ℝ)
    (hcap : ∀ a : TimeInterval T, ∀ x, |physicalKSHeightSlope φ hφ ((s:ℝ)+a.val) x| ≤ M)
    (hsmall : 4*Real.exp ((1/2:ℝ)*T.val)*M*T.val^(3/4:ℝ) ≤ 1/2) :
    ∀ t : TimeInterval T, t.val^(1/4:ℝ)*‖h1D1 (P t)‖ ≤ 4*Real.exp ((1/2:ℝ)*T.val)*‖h1ToL2 p‖ := by
  let z := heightSlopeTrajectory T P
  let A := 2*Real.exp ((1/2:ℝ)*T.val)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hM : 0 ≤ M := (abs_nonneg _).trans (hcap (initialTime T) 0)
  let B := fun t : TimeInterval T => t.val^(1/4:ℝ)*‖z t‖
  have hc : Continuous B := (continuous_subtype_val.rpow_const (fun t => Or.inr (by norm_num))).mul z.continuous.norm
  obtain ⟨v,_,hmax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (univ : Set (TimeInterval T)).Nonempty) hc.continuousOn
  have hsup (t : TimeInterval T) : B t ≤ B v := hmax (mem_univ t)
  have hB : 0 ≤ B v := mul_nonneg (Real.rpow_nonneg v.property.1 _) (norm_nonneg _)
  have hcancel {r : ℝ} (hr : 0 < r) : r^(1/4:ℝ)*r^(-(1/4:ℝ))=1 := by rw [← Real.rpow_add hr,add_neg_cancel,Real.rpow_zero]
  have Hfinal : B v ≤ 2*A*‖h1ToL2 p‖ := by
    rcases v.property.1.eq_or_lt with hzero|hv
    · change v.val^(1/4:ℝ)*‖z v‖ ≤ _
      rw [← hzero,Real.zero_rpow (by norm_num : (1/4:ℝ)≠0),zero_mul]
      positivity
    obtain ⟨G,hi,hG,Hz⟩ := primitive_smoothing_duhamel φ hφ s T hs p P hP v hv M hcap
    have Hlim := quarter_kernel_pair hv (mul_nonneg (mul_nonneg hA hM) hB) (fun r => ‖G r‖) hi.norm (by
      intro r hr
      let t := projIcc 0 T.val T.property r
      have htr : t.val = r := congrArg Subtype.val (projIcc_of_mem (a := (0:ℝ)) (b := T.val) T.property
        ⟨hr.1.le,hr.2.le.trans v.property.2⟩)
      have hpt := hsup t
      change t.val^(1/4:ℝ)*‖z t‖ ≤ B v at hpt
      rw [htr] at hpt
      have h₁ := mul_le_mul_of_nonneg_right hpt (Real.rpow_nonneg hr.1.le (-(1/4:ℝ)))
      have hx : (r^(1/4:ℝ)*‖z t‖)*r^(-(1/4:ℝ)) = ‖z t‖ := by
        calc _ = (r^(1/4:ℝ)*r^(-(1/4:ℝ)))*‖z t‖ := by ring
             _ = _ := by rw [hcancel hr.1,one_mul]
      rw [hx] at h₁
      refine (hG r hr).trans ?_
      change A*(v.val-r)^(-(1/4:ℝ))*(M*‖z t‖) ≤ _
      have h := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) (-(1/4:ℝ)))) hM)
      linarith only [h])
    have hvpow := Real.rpow_nonneg hv.le (1/4:ℝ)
    have h₁ := mul_le_mul_of_nonneg_left (Hz.trans (add_le_add_right Hlim _)) hvpow
    have hpow : v.val^(1/4:ℝ)*v.val^(1/2:ℝ)=v.val^(3/4:ℝ) := by
      rw [← Real.rpow_add hv]; norm_num
    have hsrc : v.val^(1/4:ℝ)*(A*v.val^(-(1/4:ℝ))*‖h1ToL2 p‖)=A*‖h1ToL2 p‖ := by
      calc _ = (v.val^(1/4:ℝ)*v.val^(-(1/4:ℝ)))*(A*‖h1ToL2 p‖) := by ring
           _ = _ := by rw [hcancel hv,one_mul]
    change v.val^(1/4:ℝ)*‖z v‖ ≤ v.val^(1/4:ℝ)*(A*v.val^(-(1/4:ℝ))*‖h1ToL2 p‖+
      2*(A*M*B v)*v.val^(1/2:ℝ)) at h₁
    rw [mul_add,hsrc] at h₁
    have hs' : 2*A*M*v.val^(3/4:ℝ) ≤ 1/2 := by
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv.le v.property.2 (by norm_num)) (by positivity : 0 ≤ 2*A*M)).trans ?_
      have he : 2*A = 4*Real.exp ((1/2:ℝ)*T.val) := by dsimp only [A]; ring
      rw [he]; exact hsmall
    have hcost : v.val^(1/4:ℝ)*(2*(A*M*B v)*v.val^(1/2:ℝ)) ≤ (1/2:ℝ)*B v := by
      calc _ = (2*A*M)*(v.val^(1/4:ℝ)*v.val^(1/2:ℝ))*B v := by ring
           _ ≤ _ := by rw [hpow]; exact mul_le_mul_of_nonneg_right hs' hB
    change B v ≤ _ at h₁
    linarith only [h₁,hcost]
  intro t
  exact (hsup t).trans (Hfinal.trans_eq (by dsimp only [A]; ring))

end KS.Stability
