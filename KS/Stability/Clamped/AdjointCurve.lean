import KS.Stability.Clamped.SectionWeakEquation
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology BoundedContinuousFunction
namespace KS.Stability
variable {T : ℝ≥0}
local instance : IsFiniteMeasure cellMeasure := ⟨by simp [cellMeasure]⟩

/-- A joint continuous coefficient gives a norm-continuous L² path on the
reference cell. Clipping is only used to represent the restricted measure. -/
theorem cell_curve (F : C(TimeInterval T × ℝ,ℝ)) :
    ∃ G : C(TimeInterval T,CellL2),∀ t, (G t : ℝ → ℝ) =ᵐ[cellMeasure] fun y => F (t,y) := by
  let I := Icc (0:ℝ) 1
  let θ : C(ℝ,I) := ⟨projIcc 0 1 zero_le_one,continuous_projIcc⟩
  let K : C(TimeInterval T × I,ℝ) := ⟨_,F.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  let B := ContinuousMap.linearIsometryBoundedOfCompact I ℝ ℝ
  let C := BoundedContinuousFunction.compContinuousCLM ℝ ℝ θ
  let L := BoundedContinuousFunction.toLp (E := ℝ) 2 cellMeasure ℝ
  let G : C(TimeInterval T,CellL2) := ⟨fun t => L (C (B (K.curry t))),
    L.continuous.comp (C.continuous.comp (B.continuous.comp K.curry.continuous))⟩
  refine ⟨G,fun t => ?_⟩
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := cellMeasure) (𝕜 := ℝ)
    (C (B (K.curry t))),ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with y hy hm
  refine hy.trans ?_
  change F (t,(projIcc 0 1 zero_le_one y).val) = F (t,y)
  rw [projIcc_of_mem zero_le_one ⟨hm.1.le,hm.2⟩]

theorem actual_adjoint_curve (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0 < d t)
    (v e : ℝ) (g : ℝ → ℝ) (hg : ContDiff ℝ 4 g) :
    ∃ G : C(TimeInterval T,CellL2),∀ t,(G t : ℝ → ℝ) =ᵐ[cellMeasure]
      pulledAdjoint (l t) (d t) v e (physicalKSHeightSlope φ hφ (s+t.val)) g := by
  let F : TimeInterval T × ℝ → ℝ × ℝ := fun p => (s+p.1.val,l p.1 + d p.1*p.2)
  have hc : Continuous F := (continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
    ((l.continuous.comp continuous_fst).add ((d.continuous.comp continuous_fst).mul continuous_snd))
  have hm (p : TimeInterval T × ℝ) : F p ∈ Ioi (0:ℝ) ×ˢ univ := ⟨add_pos_of_pos_of_nonneg hs p.1.property.1,mem_univ _⟩
  have H := (Complex.continuous_re.comp_continuousOn
    (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ 2 (by norm_num))).comp_continuous hc hm
  have hx : Continuous (fun p : TimeInterval T × ℝ => deriv (physicalKSHeightSlope φ hφ (s+p.1.val)) (l p.1 + d p.1*p.2)) := by
    refine ((continuous_const (y := (2:ℝ))).mul H).congr (fun p => ?_)
    simpa only [F,Pi.mul_apply,Function.comp_apply,iteratedDeriv_one] using (congrFun (physicalKSHeightSlope_iteratedDeriv φ hφ (add_pos_of_pos_of_nonneg hs p.1.property.1) 1 (by decide)) (l p.1 + d p.1*p.2)).symm
  have hu := (pulledPhysicalSlope φ hφ s hs l d).continuous
  change Continuous (fun p : TimeInterval T × ℝ => physicalKSHeightSlope φ hφ (s+p.1.val) (l p.1+d p.1*p.2)) at hu
  have hi : Continuous (fun p : TimeInterval T × ℝ => (d p.1)⁻¹) := (d.continuous.comp (continuous_fst (Y := ℝ))).inv₀ (fun p => (hd p.1).ne')
  have h0 := hg.continuous.comp (continuous_snd (X := TimeInterval T))
  have h1 := (hg.continuous_deriv (by decide)).comp (continuous_snd (X := TimeInterval T))
  have h2 := (hg.continuous_iteratedDeriv 2 (by decide)).comp (continuous_snd (X := TimeInterval T))
  have h4 := (hg.continuous_iteratedDeriv' 4).comp (continuous_snd (X := TimeInterval T))
  let J := fun p : TimeInterval T × ℝ => pulledAdjoint (l p.1) (d p.1) v e (physicalKSHeightSlope φ hφ (s+p.1.val)) g p.2
  have hJ : Continuous J := by
    dsimp only [J,pulledAdjoint]; simp only [div_eq_mul_inv,mul_inv_rev]
    apply Continuous.add
    · apply Continuous.sub
      · exact ((hi.pow 4).neg.mul h4).sub ((hi.pow 2).mul h2)
      · exact (((continuous_const.add (continuous_const.mul continuous_snd)).sub hu).mul hi).mul h1
    · exact (hx.sub (continuous_const.mul (hi.mul continuous_const))).mul h0
  exact cell_curve ⟨J,hJ⟩

end KS.Stability