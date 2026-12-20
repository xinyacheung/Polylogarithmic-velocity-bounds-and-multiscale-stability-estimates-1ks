import KS.Stability.Localization.DissipationPaid
open Set MeasureTheory Filter
namespace KS.Stability
set_option maxHeartbeats 1000000
theorem local_box_time_integrable {a b l h : ℝ} (ab : a≤b) (lh : l≤h) (f : ℝ→ℝ→ℝ)
    (cf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc l h)) :
    IntervalIntegrable (fun t => ∫ y in l..h,f t y) volume a b := by
  obtain ⟨I,_,_,_⟩ := finite_HL_rectangle_integrals ab lh f cf
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab]
  simp only [intervalIntegral.integral_of_le lh]
  exact I.integral_prod_left
theorem local_dissipation_slice (d : ℝ→ℝ) (cd : ContinuousOn d (Icc (-1:ℝ) 1)) :
    (∫ y in (-(1/2):ℝ)..1/2,(d y)^2)≤16*(∫ y in (-1:ℝ)..1,finiteHLEnergyCutoff 0 y*(d y)^2) := by
  let w := fun y => finiteHLEnergyCutoff 0 y*(d y)^2
  have cw : ContinuousOn w (Icc (-1:ℝ) 1) := (finite_HL_energy_cutoff_cont 0).continuousOn.mul (cd.pow 2)
  have lh : (-1:ℝ)≤1 := by norm_num
  have lh' : (-(1/2):ℝ)≤1/2 := by norm_num
  have core : Icc (-(1/2):ℝ) (1/2)⊆Icc (-1:ℝ) 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  have localD : IntervalIntegrable (fun y => (d y)^2) volume (-(1/2):ℝ) (1/2) := ((cd.pow 2).mono core).intervalIntegrable_of_Icc lh'
  have localW : IntervalIntegrable w volume (-(1/2):ℝ) (1/2) := (cw.mono core).intervalIntegrable_of_Icc lh'
  have point (y : ℝ) (hy : y∈Icc (-(1/2):ℝ) (1/2)) : (d y)^2≤16*w y := by
    have H := mul_le_mul_of_nonneg_right (finite_HL_energy_cutoff_core hy) (sq_nonneg (d y))
    dsimp only [w]; linarith only [H]
  have first := intervalIntegral.integral_mono_on (μ:=volume) lh' localD (localW.const_mul 16) point
  have n : ∀ y,0≤w y := fun y => mul_nonneg (finite_HL_energy_cutoff_nonneg y) (sq_nonneg (d y))
  have widen := intervalIntegral.integral_mono_interval (μ:=volume) (f:=w)
    (by norm_num : (-1:ℝ)≤ -(1/2)) lh' (by norm_num : (1/2:ℝ)≤1)
    (Eventually.of_forall n) (cw.intervalIntegrable_of_Icc lh)
  rw [intervalIntegral.integral_const_mul] at first
  exact first.trans (mul_le_mul_of_nonneg_left widen (by norm_num : (0:ℝ)≤16))

theorem local_dissipation_core {a b : ℝ} (ab : a≤b) (d : ℝ → ℝ → ℝ)
    (cd : ContinuousOn (Function.uncurry d) (Icc a b ×ˢ Icc (-1:ℝ) 1)) :
    (∫ t in a..b,∫ y in (-(1/2):ℝ)..1/2,(d t y)^2)≤
      16*(∫ t in a..b,∫ y in (-1:ℝ)..1,finiteHLEnergyCutoff 0 y*(d t y)^2) := by
  let w : ℝ→ℝ→ℝ := fun t y => finiteHLEnergyCutoff 0 y*(d t y)^2
  let m : ℝ→ℝ→ℝ := fun t y => (d t y)^2
  let box := Icc a b ×ˢ Icc (-1:ℝ) 1
  let inner := Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)
  have lh : (-1:ℝ)≤1 := by norm_num
  have lh' : (-(1/2):ℝ)≤1/2 := by norm_num
  have core : Icc (-(1/2):ℝ) (1/2)⊆Icc (-1:ℝ) 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  have cK : ContinuousOn (fun z : ℝ×ℝ => finiteHLEnergyCutoff 0 z.2) box :=
    ((finite_HL_energy_cutoff_cont 0).comp continuous_snd).continuousOn
  have cm : ContinuousOn (Function.uncurry m) box := cd.pow 2
  have cw : ContinuousOn (Function.uncurry w) box := cK.mul cm
  have small : ContinuousOn (Function.uncurry m) inner := cm.mono (prod_mono Subset.rfl core)
  have times := local_box_time_integrable ab lh' m small
  have timew := local_box_time_integrable ab lh w cw
  have slices (t : ℝ) (ht : t∈Icc a b) : (∫ y in (-(1/2):ℝ)..1/2,m t y)≤16*(∫ y in (-1:ℝ)..1,w t y) := by
    have map : Continuous (fun y : ℝ => (t,y)) := continuous_const.prodMk continuous_id
    have loc : MapsTo (fun y : ℝ => (t,y)) (Icc (-1:ℝ) 1) box := fun y hy => ⟨ht,hy⟩
    exact local_dissipation_slice (d t) (cd.comp map.continuousOn loc)
  have C := intervalIntegral.integral_mono_on (μ:=volume) ab times (timew.const_mul 16) slices
  rwa [intervalIntegral.integral_const_mul] at C
end KS.Stability
