import KS.Stability.Ritz.HalflineKernelData
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
open Set MeasureTheory MeasureTheory.Measure Filter
namespace KS.Stability.ForwardPhase

noncomputable abbrev shear : (ℝ×ℝ)≃ᵐ(ℝ×ℝ):=MeasurableEquiv.shearAddRight ℝ
def up : Set (ℝ×ℝ):={p|p.1<p.2}
private theorem up_meas : MeasurableSet up:=measurableSet_lt measurable_fst measurable_snd

theorem shear_half :
    let μ:=ritzHalfMeasure
    MeasurePreserving shear (μ.prod μ) ((μ.prod μ).restrict up):=by
  intro μ;let m:Measure (ℝ×ℝ):=volume.prod volume
  let Q:=Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
  let S:=up∩Q
  have sm:MeasurableSet S:=up_meas.inter (measurableSet_Ioi.prod measurableSet_Ioi)
  have pre:shear ⁻¹' S=Q:=by
    ext ⟨x,y⟩
    change (x<x+y ∧ 0<x ∧ 0<x+y)↔0<x ∧ 0<y
    constructor
    · rintro ⟨h,a,c⟩;exact ⟨a,by linarith⟩
    · rintro ⟨a,b⟩;exact ⟨by linarith,a,by linarith⟩
  have original:μ.prod μ=m.restrict Q:=Measure.prod_restrict _ _
  have P:MeasurePreserving shear m m:=measurePreserving_prod_add (volume:Measure ℝ) volume
  refine ⟨P.measurable,?_⟩;rw [original,Measure.restrict_restrict up_meas,←show S=up∩Q from rfl,←pre,←Measure.restrict_map P.measurable sm,P.map_eq]

theorem symmetric_integrable_of_shear (F:ℝ×ℝ→ℝ) (sym:∀ s t,F (s,t)=F (t,s))
    (I:Integrable (fun p=>F (shear p)) (ritzHalfMeasure.prod ritzHalfMeasure)):
    Integrable F (ritzHalfMeasure.prod ritzHalfMeasure):=by
  let μ:=ritzHalfMeasure;let ν:=μ.prod μ
  have B:IntegrableOn F up ν:=(shear_half.integrable_comp_emb shear.measurableEmbedding).mp I
  let Z:=up.indicator F
  have iz:Integrable Z ν:=B.integrable_indicator up_meas
  have sw:MeasurePreserving Prod.swap ν ν:=measurePreserving_swap
  have isw:Integrable (fun p:ℝ×ℝ=>Z p.swap) ν:=(sw.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr iz
  apply (iz.add isw).congr
  have ae:∀ᵐ p ∂ν,p.1≠p.2:=by
    apply (ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    filter_upwards with x
    let : NullSingletonClass μ:=by change NullSingletonClass (volume.restrict (Ioi (0:ℝ)));infer_instance
    filter_upwards [ae_ne (μ:=μ) x] with y hy
    exact Ne.symm hy
  filter_upwards [ae] with p hp
  rcases lt_or_gt_of_ne hp with h|h
  · simp [Z,up,h,not_lt.mpr h.le]
  · simp [Z,up,h,not_lt.mpr h.le,sym p.1 p.2,Prod.swap]

theorem symmetric_half_integral (F:ℝ×ℝ→ℝ) (sym:∀ s t,F (s,t)=F (t,s))
    (I:Integrable F (ritzHalfMeasure.prod ritzHalfMeasure)):
    (∫ p,F p ∂ritzHalfMeasure.prod ritzHalfMeasure)=
      2*(∫ s in Ioi (0:ℝ),∫ y in Ioi (0:ℝ),F (s,s+y)) ∧
    (∫ p,F p ∂ritzHalfMeasure.prod ritzHalfMeasure)=
      2*(∫ y in Ioi (0:ℝ),∫ s in Ioi (0:ℝ),F (s,s+y)):=by
  let μ:=ritzHalfMeasure
  let ν:=μ.prod μ
  let Z:=up.indicator F
  have iz:Integrable Z ν:=I.indicator up_meas
  have sw:MeasurePreserving Prod.swap ν ν:=measurePreserving_swap
  have isw:Integrable (fun p:ℝ×ℝ=>Z p.swap) ν:=sw.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding |>.mpr iz
  have ae:∀ᵐ p ∂ν,p.1≠p.2:=by
    apply (ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    filter_upwards with x
    let : NullSingletonClass μ:=by change NullSingletonClass (volume.restrict (Ioi (0:ℝ)));infer_instance
    filter_upwards [ae_ne (μ:=μ) x] with y hy
    exact Ne.symm hy
  have sum:F=ᵐ[ν] (fun p=>Z p+Z p.swap):=by
    filter_upwards [ae] with p hp
    rcases lt_or_gt_of_ne hp with h|h
    · simp [Z,up,h,not_lt.mpr h.le]
    · simp [Z,up,h,not_lt.mpr h.le,sym p.1 p.2,Prod.swap]
  have iz2:(∫ p,Z p.swap ∂ν)=∫ p,Z p ∂ν:=sw.integral_comp MeasurableEquiv.prodComm.measurableEmbedding _
  have X:(∫ p,F p ∂ν)=2*(∫ p,F (shear p) ∂ν):=by
    rw [integral_congr_ae sum,integral_add iz isw,iz2,←two_mul]
    congr 1
    rw [show (∫ p,Z p ∂ν)=∫ p in up,F p ∂ν from integral_indicator up_meas]
    exact (shear_half.integral_comp shear.measurableEmbedding F).symm
  have J:Integrable (fun p=>F (shear p)) ν:=(shear_half.integrable_comp_emb shear.measurableEmbedding).mpr I.integrableOn
  have X1:=X.trans (congrArg (2*·) (integral_prod _ J))
  refine ⟨X1,X1.trans ?_⟩
  apply congrArg (2*·);exact integral_integral_swap J
end KS.Stability.ForwardPhase
