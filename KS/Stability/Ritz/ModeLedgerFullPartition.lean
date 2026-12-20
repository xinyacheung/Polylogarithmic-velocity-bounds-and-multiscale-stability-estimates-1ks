import KS.Stability.Ritz.ModeLedgerParityJets
open Set MeasureTheory Filter
namespace KS.Stability.RitzModeLedger

noncomputable def formOn (μ : Measure ℝ) (W B A f : ℝ→ℝ) : ℝ :=
  (∫ x,W x*(deriv (deriv f) x)^2 ∂μ)+(∫ x,B x*(deriv f x)^2 ∂μ)+(∫ x,A x*(f x)^2 ∂μ)

noncomputable def curvOn (μ : Measure ℝ) (f : ℝ→ℝ) : ℝ :=
  ∫ x,(deriv (deriv f) x)^2 ∂μ

theorem full_line_partition (W B A f : ℝ→ℝ) (wm:Measurable W) (bm:Measurable B) (am:Measurable A)
    (we:∀ x,W (-x)=W x) (be:∀ x,B (-x)=B x) (ae:∀ x,A (-x)=A x)
    (ac:∀ a b,AbsolutelyContinuousOnInterval f a b)
    (ad:∀ a b,AbsolutelyContinuousOnInterval (deriv f) a b)
    (gi:MemLp (deriv (deriv f)) 2 volume)
    (hw:Integrable (fun x=>W x*(deriv (deriv f) x)^2))
    (hb:Integrable (fun x=>B x*(deriv f x)^2)) (ha:Integrable (fun x=>A x*(f x)^2)) :
    let μ:=ritzHalfMeasure
    let e:=parityPart 1 f
    let o:=parityPart (-1) f
    curvOn volume f=2*(curvOn μ e+curvOn μ o) ∧ formOn volume W B A f=2*(formOn μ W B A e+formOn μ W B A o) := by
  intro μ e o
  have K (a:ℝ→ℝ) (hm:Measurable a) (he:∀ x,a (-x)=a x) (I:Integrable (fun x=>a x*(deriv (deriv f) x)^2)) :
      (∫ x,a x*(deriv (deriv f) x)^2)=2*((∫ x,a x*(deriv (deriv e) x)^2 ∂μ)+(∫ x,a x*(deriv (deriv o) x)^2 ∂μ)) := by
    have swap (s:ℝ) : (∫ x,a x*(parityPart s (deriv (deriv f)) x)^2 ∂μ)=(∫ x,a x*(deriv (deriv (parityPart s f)) x)^2 ∂μ) := by
      apply integral_congr_ae
      have EQ:=(parity_jets s f ac ad).2.1.filter_mono (MeasureTheory.ae_mono (Measure.restrict_le_self (μ:=volume) (s:=Ioi 0)))
      filter_upwards [EQ] with x hx;rw [hx]
    rw [parity_weight_split a (deriv (deriv f)) hm (measurable_deriv _) he I,swap,swap]
  have C:=K (fun _=>1) measurable_const (fun _=>rfl) (by simpa using gi.integrable_sq)
  have D:=parity_weight_split B (deriv f) bm (measurable_deriv _) be hb
  have L:=parity_weight_split A f am (ac_continuous f ac).measurable ae ha
  have W0:=K W wm we hw
  change _=2*((∫ x,B x*(parityPart 1 (deriv f) x)^2 ∂μ)+(∫ x,B x*(parityPart (-1) (deriv f) x)^2 ∂μ)) at D
  have de : deriv e=parityPart (-1) (deriv f):=(parity_jets 1 f ac ad).1
  have do' : deriv o=parityPart 1 (deriv f):=by simpa [o] using (parity_jets (-1) f ac ad).1
  rw [←de,←do'] at D
  refine ⟨by simpa [curvOn] using C,?_⟩
  unfold formOn
  linarith only [W0,D,L]

end KS.Stability.RitzModeLedger
