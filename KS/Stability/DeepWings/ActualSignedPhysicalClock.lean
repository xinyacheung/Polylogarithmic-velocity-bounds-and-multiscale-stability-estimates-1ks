import KS.Stability.DeepWings.ActualNativeClockAcrossGrid
open Set Filter MeasureTheory
open scoped BigOperators
namespace KS.Stability

/-- Total signed rate of one physical bad set on any temporal refinement.
The negative reserve is charged once over the closed-right physical window. -/
theorem actual_deep_wing_one_signed_clock_across_grid {n : ℕ}
    (t : Fin (n+1)→ℝ) (ord : Monotone t) (T : Fin n→ℝ)
    (clock : ∀ i,t i.castSucc+T i=t i.succ)
    (bad : Set ℝ) (bm : MeasurableSet bad) (K reserve : ℝ) :
    let r := fun i a => bad.indicator (fun _ : ℝ=>K) (t i.castSucc+T i-a)-reserve
    (∀ i,IntervalIntegrable (r i) volume 0 (T i)) ∧
    (∑ i,∫ a in 0..T i,r i a)=
      K*((volume.restrict (Ioc (t 0) (t (Fin.last n)))).real bad)-
        reserve*(t (Fin.last n)-t 0) := by
  intro r
  let f := fun i a => bad.indicator (fun _ : ℝ=>K) (t i.castSucc+T i-a)
  have pay := actual_deep_wing_one_physical_clock_across_grid t ord T clock bad bm K
  have one := actual_deep_wing_one_physical_clock_across_grid t ord T clock Set.univ MeasurableSet.univ reserve
  have area : (volume.restrict (Ioc (t 0) (t (Fin.last n)))).real univ=t (Fin.last n)-t 0 := by
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (ord (Fin.zero_le _)))]
  have sum₁ : (∑ i,∫ a in 0..T i,f i a)=
      K*((volume.restrict (Ioc (t 0) (t (Fin.last n)))).real bad) := by
    have H := pay.2
    change (∑ i,2*(∫ a in 0..T i,f i a))=2*K*_ at H
    rw [←Finset.mul_sum] at H
    linarith only [H]
  have sum₂ : (∑ i,∫ _ in 0..T i,reserve)=reserve*(t (Fin.last n)-t 0) := by
    have H := one.2
    simp only [Set.indicator_univ,area] at H
    rw [←Finset.mul_sum] at H
    linarith only [H]
  refine ⟨fun i=>(pay.1 i).sub intervalIntegrable_const,?_⟩
  have subtract (i : Fin n) : (∫ a in 0..T i,r i a)=
      (∫ a in 0..T i,f i a)-(∫ _ in 0..T i,reserve) :=
    intervalIntegral.integral_sub (pay.1 i) intervalIntegrable_const
  simp_rw [subtract]
  rw [Finset.sum_sub_distrib,sum₁,sum₂]

/-- A power-saving occupation rate pays the retained depth if the
saving exceeds the depth exponent loss. The threshold is chosen
before the window length and the particular bad set. -/
theorem actual_deep_wing_depth_pays_signed_clock {C M δ loss : ℝ}
    (Cp : 0≤C) (_Mp : 0≤M) (gap : loss<δ) :
    ∀ᶠ V : ℝ in Filter.atTop,∀ H B : ℝ,0≤H → B≤M*H*V^(-δ) →
      (C*V^(4/3:ℝ))*B≤(V^(4/3-loss)/2048)*H := by
  have p : 0<δ-loss := sub_pos.mpr gap
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop p).eventually (eventually_ge_atTop (2048*C*M))] with V V1 big
  intro H B H0 rare
  have vp := zero_lt_one.trans_le V1
  have h := mul_le_mul_of_nonneg_right big (Real.rpow_nonneg vp.le (4/3-δ))
  rw [←Real.rpow_add vp,show δ-loss+(4/3-δ)=4/3-loss by ring] at h
  have q : V^(4/3:ℝ)*V^(-δ)=V^(4/3-δ) := by
    rw [←Real.rpow_add vp]
    congr 1
  calc
    _ ≤ (C*V^(4/3:ℝ))*(M*H*V^(-δ)) :=
      mul_le_mul_of_nonneg_left rare (mul_nonneg Cp (Real.rpow_nonneg vp.le _))
    _ = C*M*V^(4/3-δ)*H := by
      calc
        _ = C*M*(V^(4/3:ℝ)*V^(-δ))*H := by ring
        _ = _ := by rw [q]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ H0
      linarith only [h]



end KS.Stability
