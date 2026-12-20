import KS.Stability.Estimates.ConservativeJointJets
import KS.Stability.Estimates.UnitaryWallTransport
open Set MeasureTheory
open scoped NNReal ContDiff
namespace KS.Stability
variable {T : ℝ≥0}

noncomputable def pulledPhysicalSlope (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s : ℝ) (hs : 0 < s)
    (l d : C(TimeInterval T,ℝ)) : C(TimeInterval T × ℝ,ℝ) := by
  let F : TimeInterval T × ℝ → ℝ × ℝ := fun p => (s+p.1.val,l p.1 + d p.1*p.2)
  have hc : Continuous F := (continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
    ((l.continuous.comp continuous_fst).add ((d.continuous.comp continuous_fst).mul continuous_snd))
  have hU : ContinuousOn (Function.uncurry (physicalKSHeightSlope φ hφ)) (Ioi (0 : ℝ) ×ˢ univ) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ 1 (by norm_num)))
  exact ⟨_,hU.comp_continuous hc (fun p => ⟨add_pos_of_pos_of_nonneg hs p.1.property.1,mem_univ _⟩)⟩

noncomputable def clampedEntry (d : C(TimeInterval T,ℝ)) (hd : ∀ t, 0 < d t)
    (U : C(TimeInterval T × ℝ,ℝ)) (v e : ℝ) (f g : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) : C(TimeInterval T,ℝ) := by
  let K := fun (t : TimeInterval T) (y : ℝ) =>
    -(d t)⁻¹^4*iteratedDeriv 2 f y*iteratedDeriv 2 g y +
    (d t)⁻¹^2*deriv f y*deriv g y +
    (((v+e*y-U (t,y))/d t)*deriv f y + (e/(2*d t))*f y)*g y
  have hd' : Continuous (fun p : TimeInterval T × ℝ => (d p.1)⁻¹) :=
    (d.continuous.comp continuous_fst).inv₀ (fun p => (hd p.1).ne')
  have hf1 := (hf.continuous_deriv (by decide)).comp (continuous_snd (X := TimeInterval T))
  have hg1 := (hg.continuous_deriv (by decide)).comp (continuous_snd (X := TimeInterval T))
  have hf2 := (hf.continuous_iteratedDeriv (m := 2) (by decide)).comp (continuous_snd (X := TimeInterval T))
  have hg2 := (hg.continuous_iteratedDeriv (m := 2) (by decide)).comp (continuous_snd (X := TimeInterval T))
  have h0 := hf.continuous.comp (continuous_snd (X := TimeInterval T))
  have h1 := hg.continuous.comp (continuous_snd (X := TimeInterval T))
  have hU := U.continuous
  have hK : Continuous K.uncurry := by
    dsimp only [K,Function.uncurry]; simp only [div_eq_mul_inv,mul_inv_rev]; fun_prop
  exact ⟨_,intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hK 0 1⟩

end KS.Stability