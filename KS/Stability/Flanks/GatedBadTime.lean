import KS.Stability.Flanks.AmplitudeGate
import KS.Stability.DeepWings.ActualShapeClockFromIntervals
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
namespace KS.Stability

/-- Charge the union of exceptional times from all closed isolation
windows. The startup endpoints have zero measure. Below the jump gate,
no curvature estimate or sign of the physical half-jump is required. -/
theorem macro_flank_gated_bad_time {ι : Type*} (I : Finset ι) {a b M σ θ β amp B : ℝ}
    (M1 : 1≤M) (ap : 0<amp) (s f : ι→ℝ) (A C : ι→ℝ→ℝ)
    (win : ∀ i∈I,a≤s i ∧ s i≤f i ∧ f i≤b) :
    let a₀:=amp*M^(1-θ)
    let G:=fun i t=>macroFlankAmplitudeGate a₀ (A i t)*C i t
    let μ:=(volume : Measure ℝ).restrict (Ioc a b)
    (∀ i∈I,∀ t∈Ioc (s i) (f i),0≤C i t) →
    (∀ i∈I,IntervalIntegrable (G i) volume (s i) (f i)) →
    (∑ i∈I,∫ t in s i..f i,G i t)≤B*(b-a)*M^(3-β) →
    ∃ bad : Set ℝ,MeasurableSet bad ∧ μ.real bad≤(B/amp^3)*(b-a)*M^(-β+30*σ+3*θ) ∧
      ∀ t,t∉bad → ∀ i∈I,t∈Icc (s i) (f i) → a₀≤A i t → C i t<(A i t)^3*M^(-30*σ) := by
  classical
  intro a₀ G μ pos ii pay
  have vp:=zero_lt_one.trans_le M1
  have a₀p : 0<a₀:=mul_pos ap (Real.rpow_pos_of_pos vp _)
  let P:=fun i=>(Ioc (s i) (f i)).indicator (G i)
  let mass:=fun t=>∑ i∈I,P i t
  let level:=a₀^3*M^(-30*σ)
  have lp : 0<level:=mul_pos (pow_pos a₀p _) (Real.rpow_pos_of_pos vp _)
  have rest (i : ι) (hi : i∈I) : μ.restrict (Ioc (s i) (f i))=volume.restrict (Ioc (s i) (f i)):=by
    dsimp only [μ];rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc (win i hi).1 (win i hi).2.2)]
  have it (i : ι) (hi : i∈I) : Integrable (P i) μ:=by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    change Integrable (G i) (μ.restrict _)
    rw [rest i hi];exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (win i hi).2.1).mp (ii i hi)
  have nn (i : ι) (hi : i∈I) (t : ℝ) : 0≤P i t:=by
    by_cases h : t∈Ioc (s i) (f i)
    · rw [show P i t=G i t from indicator_of_mem h _];exact mul_nonneg (le_max_left ..) (pos i hi t h)
    · rw [show P i t=0 from indicator_of_notMem h _]
  have sum : (∫ t,mass t ∂μ)≤B*(b-a)*M^(3-β):=by
    rw [show (∫ t,mass t ∂μ)=∑ i∈I,∫ t,P i t ∂μ from integral_finsetSum I it]
    apply le_trans (le_of_eq (Finset.sum_congr rfl ?_)) pay
    intro i hi;simp only [P,integral_indicator measurableSet_Ioc,rest i hi,intervalIntegral.integral_of_le (win i hi).2.1]
  let starts : Set ℝ:=↑(I.image s)
  let large:={t | level≤mass t}
  let bad:=toMeasurable μ large ∪ starts
  have fin : IsFiniteMeasure μ:=by dsimp only [μ];infer_instance
  have zero : μ.real starts=0:=by
    have null : volume starts=0:=(I.image s).finite_toSet.measure_zero (μ:=volume)
    have nul : μ starts=0:=le_antisymm ((Measure.restrict_apply_le (Ioc a b) starts).trans_eq null) bot_le
    simp only [Measure.real,nul,ENNReal.toReal_zero]
  have raw:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=mass)
    (Eventually.of_forall (fun t=>Finset.sum_nonneg (fun i hi=>nn i hi t))) (integrable_finsetSum I it) level
  have bound : μ.real bad≤(B*(b-a)*M^(3-β))/level:=by
    have H:=measureReal_union_le (μ:=μ) (toMeasurable μ large) starts
    apply (le_div_iff₀ lp).mpr
    have sm : μ.real bad≤μ.real large:=by
      rw [zero,add_zero] at H
      simpa only [bad,Measure.real,measure_toMeasurable] using H
    exact (mul_le_mul_of_nonneg_right sm lp.le).trans (by simpa only [mul_comm] using raw.trans sum)
  refine ⟨bad,(measurableSet_toMeasurable ..).union (I.image s).finite_toSet.measurableSet,bound.trans_eq ?_,?_⟩
  · dsimp only [level,a₀];rw [mul_pow,←Real.rpow_natCast (M^(1-θ)) 3,←Real.rpow_mul vp.le]
    simp only [div_eq_mul_inv,mul_inv,←Real.rpow_neg vp.le]
    calc
      _ = (B*(amp^3)⁻¹)*(b-a)*(M^(3-β)*M^(-((1-θ)*3))*M^(-(-30*σ))) := by push_cast;ring
      _ = _ := by rw [←Real.rpow_add vp,←Real.rpow_add vp];congr 2;ring
  intro t outside i hi ht active
  have nstart : t∉starts:=fun mem=>outside (Or.inr mem)
  have ne : s i≠t:=fun eq=>nstart (Finset.mem_image.mpr ⟨i,hi,eq⟩)
  have tin : t∈Ioc (s i) (f i):=⟨lt_of_le_of_ne ht.1 ne,ht.2⟩
  have g : macroFlankAmplitudeGate a₀ (A i t)=1:=by
    dsimp only [macroFlankAmplitudeGate]
    have big : 2≤2*A i t/a₀:=(le_div_iff₀ a₀p).mpr (by linarith only [active])
    rw [min_eq_left (by linarith only [big]),max_eq_right zero_le_one]
  have clean : mass t<level:=lt_of_not_ge (fun h=>outside (Or.inl (subset_toMeasurable μ large h)))
  have cmp:=Finset.single_le_sum (fun j hj=>nn j hj t) hi
  change P i t≤mass t at cmp
  rw [show P i t=G i t from indicator_of_mem tin _,show G i t=C i t by dsimp only [G];rw [g,one_mul]] at cmp
  exact (cmp.trans_lt clean).trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a₀p.le active 3) (Real.rpow_nonneg vp.le _))
end KS.Stability
