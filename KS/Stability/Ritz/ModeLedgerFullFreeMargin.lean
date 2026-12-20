import KS.Stability.Ritz.ModeLedgerFullPartition
open Set MeasureTheory Filter
namespace KS.Stability.RitzModeLedger

def sectorControl (W B A : ℝ→ℝ) : Prop :=
  ∀ (f:ℝ→ℝ) (odd:Bool),DifferentiableAt ℝ f 0 →
    (∀ t,f (-t)=(if odd then -f t else f t)) →
    (∀ x≥0,AbsolutelyContinuousOnInterval f 0 x) →
    (∀ x≥0,AbsolutelyContinuousOnInterval (deriv f) 0 x) →
    MemLp (deriv (deriv f)) 2 ritzHalfMeasure →
      ∃ (c s:ℝ),0.38≤c ∧ s^2≤17000*curvOn ritzHalfMeasure f ∧
        0.03*curvOn ritzHalfMeasure f+c*((if odd then deriv f 0 else f 0)+s)^2≤
          formOn ritzHalfMeasure W B A f

theorem full_line_free_margin (W B A f:ℝ→ℝ) (wm:Measurable W) (bm:Measurable B) (am:Measurable A)
    (we:∀ x,W (-x)=W x) (be:∀ x,B (-x)=B x) (ae:∀ x,A (-x)=A x)
    (ac:∀ a b,AbsolutelyContinuousOnInterval f a b)
    (ad:∀ a b,AbsolutelyContinuousOnInterval (deriv f) a b)
    (gi:MemLp (deriv (deriv f)) 2 volume)
    (hw:Integrable (fun x=>W x*(deriv (deriv f) x)^2))
    (hb:Integrable (fun x=>B x*(deriv f x)^2)) (ha:Integrable (fun x=>A x*(f x)^2))
    (sectors:sectorControl W B A) :
    (1/1200000:ℝ)*((f 0)^2+(deriv f 0)^2+curvOn volume f)≤formOn volume W B A f := by
  let μ:=ritzHalfMeasure
  let e:=parityPart 1 f
  let o:=parityPart (-1) f
  have E:=parity_jets 1 f ac ad
  have O:=parity_jets (-1) f ac ad
  have symE(t):e (-t)=e t:=by dsimp only [e,parityPart];rw [neg_neg];ring
  have symO(t):o (-t)= -o t:=by dsimp only [o,parityPart];rw [neg_neg];ring
  obtain ⟨ce,se,cep,sec,eb⟩:=sectors e false E.2.2.2 symE (fun x _=>parity_ac 1 f ac 0 x)
    (fun x _=>E.2.2.1 0 x) (parity_curvature_mem 1 f ac ad gi)
  obtain ⟨co,so,cop,soc,ob⟩:=sectors o true O.2.2.2 symO (fun x _=>parity_ac (-1) f ac 0 x)
    (fun x _=>O.2.2.1 0 x) (parity_curvature_mem (-1) f ac ad gi)
  have f0 : e 0=f 0:=by simp [e,parityPart]
  have d0 : deriv o 0=deriv f 0:=by rw [O.1];simp [parityPart]
  change 0.03*curvOn μ e+ce*(e 0+se)^2≤formOn μ W B A e at eb
  change 0.03*curvOn μ o+co*(deriv o 0+so)^2≤formOn μ W B A o at ob
  rw [f0] at eb;rw [d0] at ob
  have E0 : 0≤curvOn μ e:=integral_nonneg (fun _=>sq_nonneg _)
  have O0 : 0≤curvOn μ o:=integral_nonneg (fun _=>sq_nonneg _)
  obtain ⟨curv,form⟩:=full_line_partition W B A f wm bm am we be ae ac ad gi hw hb ha
  have margin:=reverse_joint_schur_free_margin (θₑ:=(0.03:ℝ)) (θₒ:=0.03)
    (cₑ:=ce) (cₒ:=co) (Mₑ:=17000) (Mₒ:=17000) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  have H:=margin.2 _ _ _ _ _ _ _ _ E0 O0 sec soc eb ob
  rw [curv,form]
  apply le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) H
  exact le_min (le_min (by norm_num) (by linarith)) (le_min (by norm_num) (by linarith))

end KS.Stability.RitzModeLedger
