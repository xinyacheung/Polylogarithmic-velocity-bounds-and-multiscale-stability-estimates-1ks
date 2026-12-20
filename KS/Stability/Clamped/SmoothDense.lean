import KS.Stability.Clamped.FiniteBasis
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
open Set Filter MeasureTheory
open scoped ContDiff
namespace KS.Stability

def SmoothRep (x : CellL2) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 4 f ∧ f 0=0 ∧ f 1=0 ∧ deriv f 0=0 ∧ deriv f 1=0 ∧ f =ᵐ[cellMeasure] x

noncomputable def smoothClamped : Submodule ℝ CellL2 where
  carrier := {x | ∃ f, SmoothRep x f}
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

/-- Smooth interior tests determine the full initial L² element, including
for rough initial data. The two endpoints have zero reference measure. -/
theorem smooth_tests_separate (x y : CellL2)
    (h : ∀ v : smoothClamped,inner ℝ x v.val=inner ℝ y v.val) : x=y := by
  let z := x-y
  have H (v : smoothClamped) : inner ℝ z v.val=0 := by
    change inner ℝ (x-y) v.val=0
    rw [inner_sub_left,h v,sub_self]
  have haz := (isOpen_Ioo (a := (0:ℝ)) (b := 1)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := cellMeasure) (f := (z : ℝ → ℝ))
    (((Lp.memLp z).locallyIntegrable (by norm_num)).locallyIntegrableOn _) (by
      intro g hg hgc hs
      have h0 : (0:ℝ) ∉ tsupport g := fun hz => (lt_irrefl _) (hs hz).1
      have h1 : (1:ℝ) ∉ tsupport g := fun hz => (lt_irrefl _) (hs hz).2
      have hm : MemLp g 2 cellMeasure := hg.continuous.memLp_of_hasCompactSupport hgc
      let v := hm.toLp g
      have hv : v ∈ smoothClamped := ⟨g,hg.of_le (by simp),image_eq_zero_of_notMem_tsupport h0,
        image_eq_zero_of_notMem_tsupport h1,deriv_of_notMem_tsupport h0,deriv_of_notMem_tsupport h1,
        hm.coeFn_toLp.symm⟩
      have he := H ⟨v,hv⟩
      rw [MeasureTheory.L2.inner_def] at he
      refine (integral_congr_ae ?_).trans he
      filter_upwards [hm.coeFn_toLp] with u hu
      change g u*z u=inner ℝ (z u) (v u)
      rw [Real.inner_apply,← hu]; exact mul_comm _ _)
  have hopen : ∀ᵐ u ∂cellMeasure,u ∈ Ioo (0:ℝ) 1 := by
    dsimp only [cellMeasure]; rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  apply sub_eq_zero.mp
  apply Lp.ext
  filter_upwards [haz,hopen,Lp.coeFn_zero ℝ 2 cellMeasure] with u hu hm hz
  exact (hu hm).trans hz.symm

theorem clamped_smooth_dense : Dense (smoothClamped : Set CellL2) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  apply smooth_tests_separate
  intro v
  rw [inner_zero_left,real_inner_comm]; exact hx v.val v.property

end KS.Stability