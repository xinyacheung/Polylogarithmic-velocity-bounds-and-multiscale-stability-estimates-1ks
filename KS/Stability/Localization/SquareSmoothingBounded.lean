import KS.Stability.Localization.SquareSmoothingFourthBudget
open Set MeasureTheory Filter
namespace KS.Stability
/-- A common physical fourth mass and an averaged increment bound suffice
for the squared-velocity error. The pointwise cap is used solely for
integrability and does not enter the price. -/
theorem local_square_smoothing_bounded {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    (μ : Measure Z) [IsFiniteMeasure μ] (π : Measure H) [IsProbabilityMeasure π]
    (X : Z → ℝ) (Y : Z → H → ℝ) (Q A C : ℝ)
    (sx : StronglyMeasurable X) (sy : StronglyMeasurable (Function.uncurry Y))
    (cx : ∀ z,|X z|≤C) (cy : ∀ z h,|Y z h|≤C)
    (inc : ∀ᵐ h ∂π,(∫ z,(X z-Y z h)^4 ∂μ)≤Q) (mass : (∫ z,(X z)^4 ∂μ)≤A) :
    (∫ z,((X z)^2-∫ h,(Y z h)^2 ∂π)^2 ∂μ)≤Real.sqrt Q*Real.sqrt (128*A+8*Q) := by
  let m := μ.prod π
  let U := fun p : Z × H => X p.1
  let V := Function.uncurry Y
  have smU : StronglyMeasurable U := sx.comp_measurable measurable_fst
  have du : ∀ p : Z × H,|U p-V p|≤C+C := fun p => (abs_sub _ _).trans (add_le_add (cx p.1) (cy p.1 p.2))
  have su : ∀ p : Z × H,|U p+V p|≤C+C := fun p => (abs_add_le ..).trans (add_le_add (cx p.1) (cy p.1 p.2))
  have mem (f : Z × H → ℝ) (B : ℝ) (sf : StronglyMeasurable f) (b : ∀ p,|f p|≤B) (j : ℕ) (k : ENNReal) :
      MemLp (fun p => (f p)^j) k m :=
    MemLp.of_bound (sf.pow j).aestronglyMeasurable (B^j) (Eventually.of_forall fun p => by
      change |(f p)^j|≤B^j; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (b p) j)
  have Dm := mem _ _ (smU.sub sy) du 2 2
  have Sm := mem _ _ (smU.add sy) su 2 2
  have di := memLp_one_iff_integrable.mp (mem _ _ (smU.sub sy) du 4 1)
  have si := memLp_one_iff_integrable.mp (mem _ _ (smU.add sy) su 4 1)
  have ui := memLp_one_iff_integrable.mp (mem _ _ smU (fun p => cx p.1) 4 1)
  have ei : Integrable (fun p : Z × H => ((U p)^2-(V p)^2)^2) m := by
    apply (memLp_one_iff_integrable.mp (Dm.fun_mul (r:=1) Sm)).congr
    exact Eventually.of_forall fun p => by change (U p-V p)^2*(U p+V p)^2=((U p)^2-(V p)^2)^2; ring
  have inc' : (∫ p,(U p-V p)^4 ∂m)≤Q := by
    change (∫ p,(U p-V p)^4 ∂μ.prod π)≤Q
    rw [integral_prod_symm (fun p => (U p-V p)^4) di]
    exact (integral_mono_ae di.integral_prod_right (integrable_const Q) inc).trans_eq (by simp)
  have mass' : (∫ p,(U p)^4 ∂m)≤A := by rw [integral_prod _ ui]; simpa only [U,integral_const,probReal_univ,one_smul] using mass
  have si' := local_square_smoothing_fourth_budget m U V Q A ui di si inc' mass'
  have r := local_square_velocity_mollification μ π X Y Q (128*A+8*Q) Dm Sm ei
    (Eventually.of_forall fun z => memLp_one_iff_integrable.mp (MemLp.of_bound
      ((sy.comp_measurable (measurable_const.prodMk measurable_id)).pow 2).aestronglyMeasurable (C^2)
      (Eventually.of_forall fun h => by change |(Y z h)^2|≤C^2; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (cy z h) 2))) 
    (by simpa only [←pow_mul,show (2:ℕ)*2=4 by decide,U,V,m,Function.uncurry_def] using inc') (by simpa only [←pow_mul,show (2:ℕ)*2=4 by decide,U,V,m,Function.uncurry_def] using si')
  exact r
end KS.Stability