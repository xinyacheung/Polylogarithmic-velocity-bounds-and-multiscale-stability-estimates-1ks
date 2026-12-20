import KS.Stability.Localization.DissipationCore
open Set MeasureTheory
namespace KS.Stability
set_option maxHeartbeats 600000
theorem local_terminal_core_from_mean (U : ℝ → ℝ → ℝ) (a b K : ℝ) (ab : a<b) (k1 : 1≤K)
    (ck : ∀ i≤4,∀ y∈Icc (-1:ℝ) 1, |finiteHLEnergyCutoff i y|≤K)
    (cu : ContinuousOn (fun z : ℝ × ℝ => U z.1 z.2) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (P : (∫ y in (-1:ℝ)..1,finiteHLEnergyCutoff 0 y*(U b y)^2/2)≤
      (∫ t in a..b,∫ y in (-1:ℝ)..1,finiteHLEnergyCutoff 0 y*(U t y)^2/2)+
      (9216+4+K/2)*(∫ t in a..b,∫ y in (-1:ℝ)..1,(U t y)^2)+
      K/3*(∫ t in a..b,∫ y in (-1:ℝ)..1,|U t y|^3)) :
    (∫ y in (-(1/2):ℝ)..1/2,(U b y)^2)≤32*(9220+2*K)*((∫ t in a..b,∫ y in (-1:ℝ)..1,(U t y)^2)+
      (∫ t in a..b,∫ y in (-1:ℝ)..1,|U t y|^3)) := by
  let C := 32*(9220+2*K)
  let k := finiteHLEnergyCutoff 0
  let E := fun t => ∫ y in (-1:ℝ)..1,k y*(U t y)^2/2
  let m := fun t => ∫ y in (-1:ℝ)..1,(U t y)^2
  let n := fun t => ∫ y in (-1:ℝ)..1,|U t y|^3
  have lr : (-1:ℝ)≤1 := by norm_num
  have cut : Continuous (fun z : ℝ × ℝ => k z.2) := (finite_HL_energy_cutoff_cont 0).comp continuous_snd
  have ce : ContinuousOn (fun z : ℝ × ℝ => k z.2*(U z.1 z.2)^2/2) (Icc a b ×ˢ Icc (-1:ℝ) 1) :=
    (cut.continuousOn.mul (cu.pow (2 : ℕ))).div_const 2
  have Eint := local_box_time_integrable ab.le lr (fun t y => k y*(U t y)^2/2) ce
  have Mint := local_box_time_integrable ab.le lr (fun t y => (U t y)^2) (by apply (cu.pow 2).congr; rintro ⟨t,y⟩ _; rfl)
  have Ut t (ht : t∈Icc a b) : ContinuousOn (U t) (Icc (-1:ℝ) 1) :=
    cu.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨ht,hz⟩)
  have bnd t (ht : t∈Icc a b) : E t≤K/2*m t := by
    dsimp only [E,m]
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on lr
    · exact (((finite_HL_energy_cutoff_cont 0).continuousOn.mul ((Ut t ht).pow (2 : ℕ))).div_const 2).intervalIntegrable_of_Icc lr
    · exact (((Ut t ht).pow (2 : ℕ)).intervalIntegrable_of_Icc lr).const_mul _
    · intro y hy
      have bb := (le_abs_self _).trans (ck 0 (by decide) y hy)
      change k y*(U t y)^2/2≤K/2*(U t y)^2
      linarith only [mul_le_mul_of_nonneg_right bb (sq_nonneg (U t y))]
  have cost := intervalIntegral.integral_mono_on (μ:=volume) ab.le Eint (Mint.const_mul (K/2)) bnd
  rw [intervalIntegral.integral_const_mul] at cost
  have core := local_dissipation_slice (U b) (Ut b ⟨ab.le,le_rfl⟩)
  have face : (∫ y in (-(1/2):ℝ)..1/2,(U b y)^2)≤32*E b := by
    dsimp only [E]; rw [intervalIntegral.integral_div]; linarith only [core]
  have mm : 0≤∫ t in a..b,m t := intervalIntegral.integral_nonneg ab.le (fun _ _ => intervalIntegral.integral_nonneg lr (fun _ _ => sq_nonneg _))
  have nn : 0≤∫ t in a..b,n t := intervalIntegral.integral_nonneg ab.le (fun _ _ => intervalIntegral.integral_nonneg lr (fun _ _ => pow_nonneg (abs_nonneg _) _))
  change E b≤(∫ t in a..b,E t)+(9216+4+K/2)*(∫ t in a..b,m t)+(K/3)*(∫ t in a..b,n t) at P
  change (∫ t in a..b,E t)≤K/2*(∫ t in a..b,m t) at cost
  change _≤C*((∫ t in a..b,m t)+(∫ t in a..b,n t))
  dsimp only [C]; nlinarith only [face,P,cost,mm,nn,mul_nonneg (zero_le_one.trans k1) mm,mul_nonneg (zero_le_one.trans k1) nn]

end KS.Stability
