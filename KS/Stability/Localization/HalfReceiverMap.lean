import KS.Stability.Localization.HeightPhysicalAscoli
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace KS.Stability
/-- Halving space and time maps the physical test rectangle onto the
strong-compactness receiver and contributes precisely the area factor
four to all integrals. -/
theorem local_half_receiver_map (a b l h : ℝ) :
    let f := fun x : ℝ => (1/2:ℝ)*x
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    let σ := (volume.restrict (Ioc (2*a) (2*b))).prod (volume.restrict (Ioc (2*l) (2*h)))
    Measure.map (Prod.map f f) σ=(4:ℝ≥0∞) • μ := by
  intro f μ σ
  have fm : Measurable f := measurable_const_mul _
  have row (c d : ℝ) : Measure.map f (volume.restrict (Ioc (2*c) (2*d)))=(2:ℝ≥0∞) • volume.restrict (Ioc c d) := by
    have eq : f ⁻¹' Ioc c d=Ioc (2*c) (2*d) := by
      ext z; change (c<(1/2)*z ∧ (1/2)*z≤d) ↔ 2*c<z ∧ z≤2*d
      constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
    have Q := Measure.restrict_map (μ:=(volume : Measure ℝ)) fm (s:=Ioc c d) measurableSet_Ioc
    rw [eq] at Q
    rw [←Q,show Measure.map f volume=(2:ℝ≥0∞) • volume by
      simpa only [f,show |((1/2:ℝ))⁻¹|=2 by norm_num,ENNReal.ofReal_ofNat] using Real.map_volume_mul_left (by norm_num : (1/2:ℝ)≠0)]
    exact Measure.restrict_smul _ _ _
  dsimp only [μ,σ]
  rw [←Measure.map_prod_map _ _ fm fm,row,row,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  norm_num
end KS.Stability