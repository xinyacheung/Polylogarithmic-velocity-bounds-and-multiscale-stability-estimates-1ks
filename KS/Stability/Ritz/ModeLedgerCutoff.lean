import KS.Stability.Ritz.ModeLedgerMesh
import KS.Stability.Ritz.FiniteBlockData

open Set MeasureTheory Finset
namespace KS.Stability.RitzModeLedger

def supportInterval : Set ℝ := Ioc 0 32
noncomputable def cutoff (g : ℝ → ℝ) : ℝ → ℝ := supportInterval.indicator g
noncomputable def remainder (g : ℝ → ℝ) := cutoff (fun x => g x - projected (coeff g) x)

theorem restricted : ritzHalfMeasure.restrict supportInterval = shockRitzCellMeasure 0 32 := by
  simp only [ritzHalfMeasure,supportInterval,shockRitzCellMeasure,zero_add,
    Measure.restrict_restrict measurableSet_Ioc,Set.inter_eq_left.mpr (show Set.Ioc (0:ℝ) 32 ⊆ Set.Ioi 0 from fun x h => h.1)]

theorem cutoff_measured (T Y b g : ℝ → ℝ) (c : ℝ) :
    let μ := shockRitzCellMeasure 0 32
    measured T Y b c (cutoff g) = (∫ p : ℝ×ℝ,
      shockRitzKernel T Y p.1 p.2*g p.1*g p.2 ∂μ.prod μ) - (∫ x,b x*g x ∂μ)^2/c := by
  intro μ
  let I := supportInterval
  let K := fun p : ℝ×ℝ => shockRitzKernel T Y p.1 p.2
  have B : (fun x => b x*cutoff g x) = I.indicator (fun x => b x*g x) := by
    funext x;by_cases hx:x∈I <;> simp [cutoff,I] at hx ⊢ <;> simp [hx]
  have A : (fun p : ℝ×ℝ => K p*cutoff g p.1*cutoff g p.2) =
      (I ×ˢ I).indicator (fun p => K p*g p.1*g p.2) := by
    funext p
    by_cases h : p.1∈I <;> by_cases k : p.2∈I <;>
      simp only [cutoff,←show I=supportInterval from rfl] at * <;>
      simp [h,k]
  change (∫ p,K p*cutoff g p.1*cutoff g p.2 ∂ritzHalfMeasure.prod ritzHalfMeasure) -
    (∫ x,b x*cutoff g x ∂ritzHalfMeasure)^2/c=_
  have mb : MeasurableSet I := measurableSet_Ioc
  rw [A,B,integral_indicator (mb.prod mb),integral_indicator mb]
  rw [←Measure.prod_restrict]
  change _ - _ = _
  dsimp only [I,μ]
  rw [restricted]

theorem cutoff_projected (f : ℕ → ℝ) : cutoff (projected f) = projected f := by
  funext x
  by_cases hx : x∈supportInterval
  · exact indicator_of_mem hx _
  · rw [cutoff,indicator_of_notMem hx]
    symm
    apply sum_eq_zero
    intro i hi
    have H : x∉ Ioc (gridPoint i) (gridPoint i+1/128) := by
      intro h;apply hx
      have lo : 0≤gridPoint i := by dsimp [gridPoint];positivity
      have N : ((i+1:ℕ):ℝ)≤4096 := by exact_mod_cast (Finset.mem_range.mp hi)
      change 0<x ∧ x≤32
      refine ⟨lo.trans_lt h.1,?_⟩
      dsimp [gridPoint] at h;push_cast at N;linarith [h.2]
    rw [shockRitzBasis,indicator_of_notMem H,mul_zero]

theorem cutoff_decomposition (g : ℝ → ℝ) : cutoff g = fun x => projected (coeff g) x + remainder g x := by
  funext x
  by_cases hx : x∈supportInterval
  · simp [cutoff,remainder,hx]
  · have eq := congrFun (cutoff_projected (coeff g)) x
    simp [cutoff,hx] at eq
    simp [cutoff,remainder,hx,←eq]

theorem restricted_split (T Y b g : ℝ → ℝ) (c : ℝ) (tc : Continuous T) (yc : Continuous Y)
    (bm : MemLp b 2 (shockRitzCellMeasure 0 32)) (gi : MemLp g 2 ritzHalfMeasure) :
    let μ := shockRitzCellMeasure 0 32
    let P := projected (coeff g)
    let R := remainder g
    let cross := (∫ t,P t*(∫ s,shockRitzKernel T Y s t*R s ∂μ) ∂μ) -
      (∫ s,b s*R s ∂μ)*(∫ s,b s*P s ∂μ)/c
    measured T Y b c (cutoff g) = measured T Y b c P + measured T Y b c R + 2*cross := by
  intro μ P R cross
  have mono : μ≤ritzHalfMeasure := by change shockRitzCellMeasure 0 32≤_;rw [←restricted];exact Measure.restrict_le_self
  have pm := (projected_norm (coeff g)).1.mono_measure mono
  have rm : MemLp R 2 μ := ((gi.mono_measure mono).sub pm).indicator (show MeasurableSet supportInterval from measurableSet_Ioc).nullMeasurableSet
  have K := shock_ritz_finite_block_data (fun p => shockRitzKernel T Y p.1 p.2)
    b P R (shock_ritz_kernel_continuous T Y tc yc)
    (fun s t => by rcases lt_trichotomy s t with h | h | h <;> first | subst t;rfl | simp [shockRitzKernel,h.le,not_le.mpr h]) 0 32 c bm pm rm
  have RR : cutoff R = R := by
    change supportInterval.indicator (supportInterval.indicator _) = _
    rw [Set.indicator_indicator,Set.inter_self]; rfl
  have PP : cutoff P=P := cutoff_projected _
  have PR : cutoff (fun x => P x+R x) = cutoff g := by
    rw [←cutoff_decomposition]
    change supportInterval.indicator (supportInterval.indicator _) = _
    rw [Set.indicator_indicator,Set.inter_self]; rfl
  have A0 := cutoff_measured T Y b (fun x => P x+R x) c
  have A1 := cutoff_measured T Y b P c
  have A2 := cutoff_measured T Y b R c
  rw [PR] at A0;rw [PP] at A1;rw [RR] at A2
  rw [A0,A1,A2]
  exact K

end KS.Stability.RitzModeLedger
