import KS.Stability.Ritz.IndicatorBasis
open Set MeasureTheory
namespace KS.Stability
/-- The selected coordinates for the finite arithmetic have exact unit
L² mass; adjacent right-closed half-open cells have empty intersection. -/
theorem shock_ritz_basis_orthonormal {h:ℝ} (hp:0<h) (i j:ℕ) :
    let a:=fun k:ℕ=>(k:ℝ)*h
    let χ:=fun k:ℕ=>shockRitzBasis (a k) h
    (∫ x,χ i x*χ j x ∂ritzHalfMeasure)=if i=j then 1 else 0:=by
  intro a χ
  have ap (k:ℕ):0≤a k:=by dsimp only [a];positivity
  have W (u v:ℕ) (H:u<v):a u+h≤a v:=by
    have le:((u:ℝ)+1)≤(v:ℝ):=by exact_mod_cast Nat.succ_le_of_lt H
    simpa only [a,add_mul,one_mul] using mul_le_mul_of_nonneg_right le hp.le
  by_cases same:i=j
  · subst j;rw [ite_eq_left rfl]
    have row:=(shock_ritz_indicator_basis (ap i) (ap i) hp (fun _=>0) (χ i)).2
    change (∫ x,χ i x*χ i x ∂ritzHalfMeasure)=_ at row
    rw [row]
    have eval : (∫ u in (0:ℝ)..h,χ i (a i+u))=∫ _ in (0:ℝ)..h,1/Real.sqrt h:=by
      apply intervalIntegral.integral_congr_ae;filter_upwards with u hu
      rw [uIoc_of_le hp.le] at hu
      apply indicator_of_mem;exact ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    rw [eval,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    field_simp [(Real.sqrt_pos.mpr hp).ne'];nlinarith only [Real.sq_sqrt hp.le]
  · rw [ite_eq_right same]
    apply integral_eq_zero_of_ae;filter_upwards with x
    change χ i x*χ j x=0
    by_cases im:x∈Ioc (a i) (a i+h)
    · have jm:x∉Ioc (a j) (a j+h):=by
        intro z;rcases lt_or_gt_of_ne same with ij|ji
        · exact not_lt.mpr (im.2.trans (W i j ij)) z.1
        · exact not_lt.mpr z.2 ((W j i ji).trans_lt im.1)
      change _*(Ioc (a j) (a j+h)).indicator _ x=0;rw [indicator_of_notMem jm,mul_zero]
    · change (Ioc (a i) (a i+h)).indicator _ x*_=0;rw [indicator_of_notMem im,zero_mul]
end KS.Stability
