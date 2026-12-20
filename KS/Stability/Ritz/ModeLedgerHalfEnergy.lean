import KS.Stability.Ritz.ModeLedgerLocal
import KS.Stability.Ritz.ModeLedgerWeightExtension

open Set MeasureTheory Metric
namespace KS.Stability.RitzModeLedger

theorem half_cut_square (g : ℝ → ℝ) :
    (∫ x,(cutoff g x)^2 ∂ritzHalfMeasure)=localEnergy g := by
  have H : (fun x => (cutoff g x)^2) = supportInterval.indicator (fun x => (g x)^2) := by
    funext x;by_cases hx:x∈supportInterval <;> simp [cutoff,hx]
  rw [H,integral_indicator (show MeasurableSet supportInterval from measurableSet_Ioc),restricted]
  rfl

theorem remainder_square (g : ℝ → ℝ) :
    (∫ x,(remainder g x)^2 ∂ritzHalfMeasure)=localEnergy (remainder g) := by
  have K : cutoff (remainder g)=remainder g := by
    change supportInterval.indicator (supportInterval.indicator _) = _
    rw [Set.indicator_indicator,Set.inter_self];rfl
  have J := half_cut_square (remainder g)
  rw [K] at J;exact J

theorem half_split (h : ℝ → ℝ) (hi : Integrable h ritzHalfMeasure) :
    (∫ x,h x ∂ritzHalfMeasure)=(∫ x,h x ∂localMeasure)+(∫ x in Ioi (32:ℝ),h x) := by
  have d : Disjoint (Ioc (0:ℝ) 32) (Ioi 32) := Set.disjoint_left.mpr
    (fun x h k => (not_lt_of_ge h.2) k)
  change IntegrableOn h (Ioi (0:ℝ)) at hi
  have a : IntegrableOn h (Ioc (0:ℝ) 32) := hi.mono_set (fun _ hx => hx.1)
  have b : IntegrableOn h (Ioi (32:ℝ)) := hi.mono_set (Ioi_subset_Ioi (by norm_num))
  change (∫ x in Ioi (0:ℝ),h x) = _
  rw [←Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤32),setIntegral_union d measurableSet_Ioi a b]
  simp [localMeasure,shockRitzCellMeasure]

theorem half_weight_energy {g w : ℝ → ℝ} (l : ℕ → ℝ) (gi : MemLp g 2 ritzHalfMeasure)
    (wc : Continuous w) (cap : ∀ x, |w x|≤362)
    (fl : ∀ i<4096,∀ x∈Icc (gridPoint i) (gridPoint (i+1)),l i≤w x)
    (sl : ∀ i<4096,0.62≤l i) (tail : ∀ x≥32,0.62≤w x) :
    let E := ∫ x,(g x)^2 ∂ritzHalfMeasure
    let A := energy (coeff g)
    let B := localEnergy (remainder g)
    (A+B≤E ∧ 0.62*A≤diag l (coeff g) ∧
      diag l (coeff g)+0.62*(E-A)≤∫ x,w x*(g x)^2 ∂ritzHalfMeasure) := by
  intro E A B
  have part := local_partition g w l wc gi fl sl
  have tw := gi.integrable_sq
  have iw : Integrable (fun x => w x*(g x)^2) ritzHalfMeasure := by
    apply (tw.norm.const_mul 362).mono' (wc.aestronglyMeasurable.mul tw.aestronglyMeasurable)
    filter_upwards with x
    change ‖w x*(g x)^2‖ ≤ 362*‖(g x)^2‖
    rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (cap x) (abs_nonneg _)
  have SP := half_split _ tw
  have W := half_split _ iw
  let T := ∫ x in Ioi (32:ℝ),(g x)^2
  have eq : E = A+B+T := by change _ = energy (coeff g)+localEnergy (remainder g)+T;rw [part.1];exact SP
  have nt : 0≤T := integral_nonneg (fun _ => sq_nonneg _)
  have A0 : 0.62*A≤diag l (coeff g) := by
    change 0.62*(∑ i∈Finset.range 4096,(coeff g i)^2)≤_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (sl i (Finset.mem_range.mp hi)) (sq_nonneg _))
  have C : 0.62*T≤∫ x in Ioi (32:ℝ),w x*(g x)^2 := by
    rw [show 0.62*T=∫ x in Ioi (32:ℝ),0.62*(g x)^2 by rw [integral_const_mul]]
    apply integral_mono_ae ((tw.mono_measure (Measure.restrict_mono_set volume (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤32)))).const_mul _) (iw.mono_measure (Measure.restrict_mono_set volume (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤32))))
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(32:ℝ)))] with x hx
    exact mul_le_mul_of_nonneg_right (tail x (le_of_lt hx)) (sq_nonneg _)
  refine ⟨by linarith only [eq,nt],A0,?_⟩
  rw [W,eq]
  linarith only [part.2,C]

end KS.Stability.RitzModeLedger