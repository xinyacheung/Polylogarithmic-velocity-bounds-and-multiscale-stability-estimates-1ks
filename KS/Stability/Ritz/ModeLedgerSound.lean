import KS.Stability.Ritz.ModeLedgerBase
import KS.Stability.Ritz.RetainedError

open Complex
namespace KS.Stability.RitzModeLedger

private theorem scale_pos : (0:ℝ) < shotScale := by exact_mod_cast shot_scale_pos

theorem radius_nonneg {b : ShotIntBox} {z : ℂ} (h : b.Holds z) : 0 ≤ radius b := by
  have hr : (0:ℝ) ≤ b.re.rad := (abs_nonneg _).trans h.1
  have hi : (0:ℝ) ≤ b.im.rad := (abs_nonneg _).trans h.2
  exact add_nonneg (by exact_mod_cast hr) (by exact_mod_cast hi)

private theorem component {a : ShotIntBall} {x : ℝ} (h : a.Holds x) :
    |(a.mid:ℝ)/shotScale-x| ≤ (a.rad:ℝ)/shotScale := by
  apply (le_div_iff₀ scale_pos).mpr
  rw [←abs_of_pos scale_pos, ←abs_mul]
  rw [abs_of_pos scale_pos,sub_mul,div_mul_cancel₀ _ scale_pos.ne',abs_sub_comm,mul_comm x]
  exact h

theorem center_error {b : ShotIntBox} {z : ℂ} (h : b.Holds z) :
    ‖(center b).val - z‖ ≤ (radius b:ℝ)/shotScale := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simpa [center,RitzPhase.val,radius,add_div] using
    add_le_add (component h.1) (component h.2)

theorem center_norm {b : ShotIntBox} {z : ℂ} (h : b.Holds z) :
    ‖(center b).val‖ ≤ (upper b:ℝ)/shotScale := by
  have hr : (0:ℝ) ≤ b.re.rad := (abs_nonneg _).trans h.1
  have hi : (0:ℝ) ≤ b.im.rad := (abs_nonneg _).trans h.2
  have H := norm_le_abs_re_add_abs_im (center b).val
  dsimp [center,RitzPhase.val] at H
  rw [abs_div,abs_div,abs_of_pos scale_pos,←add_div] at H
  refine H.trans ((div_le_div_iff_of_pos_right scale_pos).mpr ?_)
  simp only [upper,Int.cast_add,Int.cast_abs]
  linarith

theorem coefficient_eq (a : Entry) (j : Fin 4) :
    RitzReadoutMode.coefficient (toMode a) j = center (channel a j) := by
  fin_cases j <;> rfl

private theorem ceil_mul (u : ℤ) :
    u ≤ ((u + shotScale - 1) / shotScale) * shotScale := by
  have E := Int.emod_add_mul_ediv (u+shotScale-1) shotScale
  have U := Int.emod_lt_of_pos (u+shotScale-1) shot_scale_pos
  nlinarith only [E,U]

theorem retained_charge (a : Entry) (j : Fin 4) (i : Fin 4096) (hk : keep a = true)
    {r c : ℂ} (ho : a.osc.Holds r) (hc : (channel a j).Holds c) :
    1/(shotScale:ℝ) + ‖(RitzReadoutMode.coefficient (toMode a) j).val‖ *
      (i.val*(2/(shotScale:ℝ)+2*((radius a.osc:ℝ)/shotScale))) +
      (radius (channel a j):ℝ)/shotScale ≤ (charge a j:ℝ)/shotScale := by
  let b := channel a j
  let p : ℝ := shotScale
  have hp : 0 < p := scale_pos
  have hi : (i.val:ℝ) ≤ 4096 := by exact_mod_cast i.isLt.le
  have ro : (0:ℝ) ≤ radius a.osc := by exact_mod_cast radius_nonneg ho
  have f : 0 ≤ 2/p+2*((radius a.osc:ℝ)/p) := by positivity
  have cn := center_norm hc
  change ‖(center b).val‖ ≤ (upper b:ℝ)/p at cn
  rw [coefficient_eq]
  have prod := mul_le_mul cn (mul_le_mul_of_nonneg_right hi f)
    (mul_nonneg (Nat.cast_nonneg _) f) ((norm_nonneg _).trans cn)
  have hc' := ceil_mul (upper b * 4096 * (2 * radius a.osc + 2))
  let v := (upper b * 4096 * (2 * radius a.osc + 2) + shotScale - 1) / shotScale
  have hcv : (upper b:ℝ)*4096*(2*(radius a.osc:ℝ)+2) ≤ (v:ℝ)*p := by
    dsimp only [v,p]
    exact_mod_cast hc'
  simp only [charge,hk,ite_true,Int.cast_add,Int.cast_one]
  change 1/p + ‖(center b).val‖ * (i.val*(2/p+2*((radius a.osc:ℝ)/p))) +
    (radius b:ℝ)/p ≤ ((radius b:ℝ)+(v:ℝ)+1)/p
  refine (add_le_add (add_le_add le_rfl prod) le_rfl).trans ?_
  field_simp [hp.ne']
  nlinarith only [hcv]

end KS.Stability.RitzModeLedger