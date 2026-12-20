import KS.Stability.Clamped.PhysicalUniformEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2
open Set Filter MeasureTheory
open scoped NNReal ContDiff
namespace KS.Stability

noncomputable abbrev cellMeasure : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
noncomputable abbrev CellL2 := Lp ℝ 2 cellMeasure

def ClampedRep (x : CellL2) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ f 0=0 ∧ f 1=0 ∧ deriv f 0=0 ∧ deriv f 1=0 ∧ f =ᵐ[cellMeasure] x

noncomputable def clampedSubspace : Submodule ℝ CellL2 where
  carrier := {x | ∃ f, ClampedRep x f}
  zero_mem' := ⟨fun _ => 0,contDiff_const,rfl,rfl,by simp,by simp,(Lp.coeFn_zero ..).symm⟩
  add_mem' := by
    rintro x y ⟨f,hf,f0,f1,df0,df1,fx⟩ ⟨g,hg,g0,g1,dg0,dg1,gy⟩
    refine ⟨f+g,hf.add hg,by simp [f0,g0],by simp [f1,g1],?_,?_,(fx.add gy).trans (Lp.coeFn_add x y).symm⟩
    all_goals rw [deriv_add (hf.differentiable (by decide) _) (hg.differentiable (by decide) _)]; simp_all
  smul_mem' := by
    rintro a x ⟨f,hf,f0,f1,df0,df1,fx⟩
    refine ⟨fun y => a*f y,contDiff_const.mul hf,by simp [f0],by simp [f1],?_,?_,?_⟩
    · simp [deriv_const_mul_field,df0]
    · simp [deriv_const_mul_field,df1]
    · filter_upwards [fx,Lp.coeFn_smul a x] with y hy hy'; rw [hy,hy']; rfl

theorem cell_inner_from_reps {x y : CellL2} {f g : ℝ → ℝ}
    (hx : f =ᵐ[cellMeasure] x) (hy : g =ᵐ[cellMeasure] y) :
    inner ℝ x y = ∫ u in (0:ℝ)..1,f u*g u := by
  rw [MeasureTheory.L2.inner_def,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  apply integral_congr_ae
  filter_upwards [hx,hy] with u hu hv
  rw [hu,hv,Real.inner_apply]

/-- Every finite collection of true clamped tests is contained in a finite
section with an orthonormal basis of clamped representatives. -/
theorem clamped_finite_test_basis (S : Finset CellL2)
    (hS : ∀ x ∈ S,x ∈ clampedSubspace) :
    ∃ (n : ℕ) (b : Fin n → ℝ → ℝ) (z : Fin n → CellL2),
      (∀ i,ClampedRep (z i) (b i)) ∧
      (∀ i j,(∫ y in (0:ℝ)..1,b j y*b i y) = if i=j then 1 else 0) ∧
      ∀ x ∈ S,∃ c : Fin n → ℝ, x=∑ i,c i • z i := by
  classical
  let V := Submodule.span ℝ (S : Set CellL2)
  let : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ S.finite_toSet
  let B := stdOrthonormalBasis ℝ V
  have hV : V ≤ clampedSubspace := Submodule.span_le.mpr hS
  have reps (i : Fin (Module.finrank ℝ V)) : ∃ f,ClampedRep (B i).val f := hV (B i).property
  choose b hb using reps
  refine ⟨_,b,fun i => (B i).val,hb,?_,?_⟩
  · intro i j
    rw [← cell_inner_from_reps (hb j).2.2.2.2.2 (hb i).2.2.2.2.2]
    change inner ℝ (B j) (B i) = _
    rw [real_inner_comm]; exact orthonormal_iff_ite.mp B.orthonormal i j
  · intro x hx
    let u : V := ⟨x,Submodule.subset_span hx⟩
    refine ⟨fun i => B.repr u i,?_⟩
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using (congrArg Subtype.val (B.sum_repr u)).symm

end KS.Stability
