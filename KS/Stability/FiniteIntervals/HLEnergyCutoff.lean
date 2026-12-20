import KS.Stability.FiniteIntervals.HLLocalEnergyFlux
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
noncomputable def finiteHLEnergyCutoff : ℕ → (ℝ → ℝ)
  | 0 => fun y => (1-y^2)^4
  | 1 => fun y => -8*y*(1-y^2)^3
  | 2 => fun y => -8*(1-y^2)^3+48*y^2*(1-y^2)^2
  | 3 => fun y => 144*y*(1-y^2)^2-192*y^3*(1-y^2)
  | _ => fun y => 144*(1-y^2)^2-1152*y^2*(1-y^2)+384*y^4

theorem finite_HL_energy_cutoff_deriv (i : ℕ) (hi : i<4) (y : ℝ) :
    HasDerivAt (finiteHLEnergyCutoff i) (finiteHLEnergyCutoff (i+1) y) y := by
  let d := hasDerivAt_id y
  have P := (hasDerivAt_const y (1:ℝ)).sub (d.pow 2)
  interval_cases i
  · convert P.pow 4 using 1 <;> try rfl
    norm_num [finiteHLEnergyCutoff]; ring
  · convert ((d.const_mul (-8)).mul (P.pow 3)) using 1 <;> try rfl
    norm_num [finiteHLEnergyCutoff]; ring
  · convert (((P.pow 3).const_mul (-8)).add (((d.pow 2).const_mul 48).mul (P.pow 2))) using 1 <;> try rfl
    norm_num [finiteHLEnergyCutoff]; ring
  · convert (((d.const_mul 144).mul (P.pow 2)).sub (((d.pow 3).const_mul 192).mul P)) using 1 <;> try rfl
    norm_num [finiteHLEnergyCutoff]; ring
theorem finite_HL_energy_cutoff_cont (i : ℕ) : Continuous (finiteHLEnergyCutoff i) := by
  match i with
  | 0 | 1 | 2 | 3 | _+4 => dsimp [finiteHLEnergyCutoff]; fun_prop
theorem finite_HL_energy_cutoff_edges (i : ℕ) (hi : i<4) :
    finiteHLEnergyCutoff i (-1)=0 ∧ finiteHLEnergyCutoff i 1=0 := by
  interval_cases i <;> norm_num [finiteHLEnergyCutoff]
theorem finite_HL_energy_cutoff_core {y : ℝ} (hy : y∈Icc (-(1/2):ℝ) (1/2)) :
    1/16≤finiteHLEnergyCutoff 0 y := by
  have h := mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)
  have w : (1/2:ℝ)≤1-y^2 := by nlinarith only [h]
  exact (by norm_num : (1/16:ℝ)=(1/2)^4).trans_le (pow_le_pow_left₀ (by norm_num) w 4)
theorem finite_HL_energy_cutoff_nonneg (y : ℝ) : 0≤finiteHLEnergyCutoff 0 y := by
  change 0≤(1-y^2)^4; positivity
theorem finite_HL_energy_cutoff_bound :
    ∃ C : ℝ,1≤C ∧ ∀ i≤4,∀ y∈Icc (-1:ℝ) 1, |finiteHLEnergyCutoff i y|≤C := by
  let B := fun i : ℕ => sSup ((fun y => |finiteHLEnergyCutoff i y|) '' Icc (-1:ℝ) 1)
  have bounded (i : ℕ) : BddAbove ((fun y => |finiteHLEnergyCutoff i y|) '' Icc (-1:ℝ) 1) :=
    (isCompact_Icc.image (finite_HL_energy_cutoff_cont i).abs).bddAbove
  have bound (i : ℕ) (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : |finiteHLEnergyCutoff i y|≤B i :=
    le_csSup (bounded i) ⟨y,hy,rfl⟩
  let C := 1+∑ i∈Finset.range 5, |B i|
  have one : 1≤C := by dsimp [C]; linarith only [Finset.sum_nonneg (s:=Finset.range 5) (fun i _ => abs_nonneg (B i))]
  refine ⟨C,one,?_⟩
  intro i hi y hy
  have p := Finset.single_le_sum (f:=fun i => |B i|) (fun i _ => abs_nonneg (B i))
    (show i∈Finset.range 5 by simpa only [Finset.mem_range] using (show i<5 by omega))
  dsimp [C]
  linarith only [bound i y hy,le_abs_self (B i),p]
end KS.Stability
