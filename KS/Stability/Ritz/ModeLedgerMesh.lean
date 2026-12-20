import KS.Stability.Ritz.ModeLedgerProjected
import KS.Stability.Ritz.TrueStepVector
import KS.Stability.Ritz.WeightedCellMass

open Set MeasureTheory Finset
set_option maxRecDepth 8000
namespace KS.Stability.RitzModeLedger

noncomputable def cellMean (g : ℝ → ℝ) (i : ℕ) : ℝ :=
  (∫ x in gridPoint i..gridPoint (i+1),g x)/(1/128)
noncomputable def coeff (g : ℝ → ℝ) (i : ℕ) : ℝ := Real.sqrt (1/128) * cellMean g i

theorem projected_measurable (f : ℕ → ℝ) : Measurable (projected f) := by
  apply Finset.measurable_fun_sum
  intro i hi
  exact measurable_const.mul (measurable_const.indicator measurableSet_Ioc)

theorem projection_cells (g : ℝ → ℝ) :
    (∀ i<4096, ∀ x∈Ioc (gridPoint i) (gridPoint i+1/128),projected (coeff g) x = cellMean g i) ∧
    (∀ x>32,projected (coeff g) x=0) ∧
    ∀ i<4096,IntervalIntegrable g volume (gridPoint i) (gridPoint (i+1)) →
      (∫ x in gridPoint i..gridPoint (i+1),g x-projected (coeff g) x)=0 := by
  have K := shock_ritz_true_step_vector g 4096 (by norm_num : (0:ℝ)<1/128)
  simpa only [coeff,cellMean,projected,gridPoint,mul_one_div,Nat.cast_ofNat,
    show (4096:ℝ)/128=32 by norm_num] using K

private theorem grid_step (i : ℕ) : gridPoint (i+1)=gridPoint i+1/128 := by
  dsimp [gridPoint];push_cast;ring

private theorem subinterval (i : ℕ) (hi : i<4096) :
    uIcc (gridPoint i) (gridPoint (i+1)) ⊆ uIcc (0:ℝ) 32 := by
  have a : 0≤gridPoint i := by dsimp [gridPoint];positivity
  have b : gridPoint (i+1)≤32 := by
    have H : ((i+1:ℕ):ℝ)≤4096 := by exact_mod_cast hi
    dsimp [gridPoint];linarith
  rw [Set.uIcc_of_le (by rw [grid_step];linarith),Set.uIcc_of_le (by norm_num)]
  exact Set.Icc_subset_Icc a b

private theorem mesh_integral (g : ℝ → ℝ) (hg : IntervalIntegrable g volume 0 32) :
    (∑ i∈range 4096,∫ x in gridPoint i..gridPoint (i+1),g x) = ∫ x in (0:ℝ)..32,g x := by
  have H := intervalIntegral.sum_integral_adjacent_intervals (n:=4096) (a:=gridPoint)
    (fun i hi => hg.mono_set (subinterval i hi))
  simpa only [gridPoint,Nat.cast_zero,zero_div,Nat.cast_ofNat,show (4096:ℝ)/128=32 by norm_num] using H

theorem mesh_energy (g w : ℝ → ℝ) (l : ℕ → ℝ) (wc : Continuous w)
    (g1 : IntervalIntegrable g volume 0 32) (g2 : IntervalIntegrable (fun x => (g x)^2) volume 0 32)
    (r2 : IntervalIntegrable (fun x => (g x-projected (coeff g) x)^2) volume 0 32)
    (fl : ∀ i<4096,∀ x∈Icc (gridPoint i) (gridPoint (i+1)),l i≤w x)
    (sl : ∀ i<4096,0.62≤l i) :
    let E := ∫ x in (0:ℝ)..32,(g x-projected (coeff g) x)^2
    energy (coeff g) + E = (∫ x in (0:ℝ)..32,(g x)^2) ∧
      diag l (coeff g)+0.62*E ≤ (∫ x in (0:ℝ)..32,w x*(g x)^2) := by
  intro E
  let R := fun i => ∫ x in gridPoint i..gridPoint (i+1),(g x-projected (coeff g) x)^2
  have er (i : ℕ) (hi : i<4096) : (∫ x in gridPoint i..gridPoint (i+1),(g x-cellMean g i)^2) = R i := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [uIoc_of_le (by rw [grid_step];linarith),grid_step] at hx
    rw [(projection_cells g).1 i hi x hx]
  have sr : (∑ i∈range 4096,R i)=E := mesh_integral _ r2
  have pp (i : ℕ) : (1/128)*(cellMean g i)^2 = (coeff g i)^2 := by
    rw [coeff,mul_pow,Real.sq_sqrt (by norm_num)]
  have scale : (4096:ℝ)*(1/128)=32 := by norm_num
  have floor' (i : ℕ) (hi:i<4096) : ∀ x∈Icc ((i:ℝ)*(1/128)) (((i:ℝ)+1)*(1/128)),l i≤w x := by
    simpa [gridPoint,div_eq_mul_inv] using fl i hi
  have B := shock_ritz_weighted_cell_mass g w 4096 l (by norm_num : (0:ℝ)<1/128) wc
    (by simpa only [Nat.cast_ofNat,scale] using g1) (by simpa only [Nat.cast_ofNat,scale] using g2) floor'
  let Q := fun i => ∫ x in gridPoint i..gridPoint (i+1),(g x-cellMean g i)^2
  dsimp only at B
  simp only [mul_one_div,Nat.cast_ofNat,show (4096:ℝ)/128=32 by norm_num] at B
  change (∑ i∈range 4096,((1/128)*(cellMean g i)^2+Q i)) = _ ∧
    (∑ i∈range 4096,l i*((1/128)*(cellMean g i)^2+Q i)) ≤ _ at B
  have sumE : (∑ i∈range 4096,Q i)=E := (sum_congr rfl (fun i hi => er i (mem_range.mp hi))).trans sr
  have rp (i : ℕ) : 0 ≤ Q i := intervalIntegral.integral_nonneg (by rw [grid_step];linarith) (fun x _ => sq_nonneg _)
  have pay : 0.62*E ≤ ∑ i∈range 4096,l i*Q i := by
    rw [←sumE,mul_sum]
    exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (sl i (mem_range.mp hi)) (rp i))
  simp only [pp,mul_add,sum_add_distrib,sumE] at B
  exact ⟨B.1,(add_le_add le_rfl pay).trans B.2⟩

end KS.Stability.RitzModeLedger
