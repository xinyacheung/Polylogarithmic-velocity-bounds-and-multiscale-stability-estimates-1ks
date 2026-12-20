import KS.Stability.Clamped.Multiplication
import KS.Stability.Clamped.AdjointCurve
open Set MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0}

theorem clamped_lower_coefficients (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e : ℝ) :
    ∃ b c : C(TimeInterval T,CellCoeffs),∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y = -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y = deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t) := by
  let I := Icc (0:ℝ) 1
  let F : TimeInterval T × I → ℝ × ℝ := fun p => (s+p.1.val,l p.1 + d p.1*p.2.val)
  have hy : Continuous (fun p : TimeInterval T × I => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hc : Continuous F := (continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
    ((l.continuous.comp continuous_fst).add ((d.continuous.comp continuous_fst).mul hy))
  have hm (p : TimeInterval T × I) : F p ∈ Ioi (0:ℝ) ×ˢ univ := ⟨add_pos_of_pos_of_nonneg hs p.1.property.1,mem_univ _⟩
  have H := (Complex.continuous_re.comp_continuousOn
    (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ 2 (by norm_num))).comp_continuous hc hm
  have hx : Continuous (fun p : TimeInterval T × I => deriv (physicalKSHeightSlope φ hφ (s+p.1.val)) (l p.1+d p.1*p.2.val)) := by
    refine ((continuous_const (y := (2:ℝ))).mul H).congr (fun p => ?_)
    simpa only [F,Pi.mul_apply,Function.comp_apply,iteratedDeriv_one] using (congrFun
      (physicalKSHeightSlope_iteratedDeriv φ hφ (add_pos_of_pos_of_nonneg hs p.1.property.1) 1 (by decide)) _).symm
  have hu := (pulledPhysicalSlope φ hφ s hs l d).continuous.comp (continuous_fst.prodMk hy)
  have hi : Continuous (fun p : TimeInterval T × I => (d p.1)⁻¹) :=
    (d.continuous.comp continuous_fst).inv₀ (fun p => (hd p.1).ne')
  let B : C(TimeInterval T × I,ℝ) := ⟨_,(((continuous_const (y := v)).add ((continuous_const (y := e)).mul hy)).sub hu).neg.mul hi⟩
  let C : C(TimeInterval T × I,ℝ) := ⟨_,hx.sub ((continuous_const (y := e)).mul (hi.mul (continuous_const (y := (2:ℝ)⁻¹))))⟩
  refine ⟨B.curry,C.curry,fun t y => ⟨?_,?_⟩⟩
  · rfl
  · change _ - e*((d t)⁻¹*2⁻¹)=_
    simp only [div_eq_mul_inv,mul_inv_rev]

end KS.Stability