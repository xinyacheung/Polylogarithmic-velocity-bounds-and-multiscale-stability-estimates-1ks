import KS.Stability.Ritz.ModeLedgerACReflection
import KS.Stability.Reverse.JointFullFreeTraces
open Set MeasureTheory Filter
namespace KS.Stability.RitzModeLedger

theorem even_integrable (v : ℝ→ℝ) (even:∀ x,v (-x)=v x) (hi:IntegrableOn v (Ioi 0)) : Integrable v := by
  have negI : IntegrableOn v (Iic 0) := by
    rw [←Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x:ℝ=> -x:=(Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,even,neg_preimage,neg_Iic,neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hi
  have tot:=negI.union hi
  simpa using tot

theorem even_full_moment (v : ℝ→ℝ) (j:ℕ) (even:∀ x,v (-x)=v x)
    (hi:IntegrableOn (fun x=>|v x| *(1+x)^j) (Ioi 0)) :
    Integrable (fun x=>|v x| *(1+|x|)^j) := by
  apply even_integrable _ (fun x=>by rw [even,abs_neg])
  apply hi.congr_fun _ measurableSet_Ioi
  intro x hx;simp [abs_of_pos (show 0<x from hx)]

theorem full_test_integrability (W B A f : ℝ→ℝ) (wm:Measurable W) (bm:Measurable B) (am:Measurable A)
    (cap:∀ x,|W x|≤362) (be:∀ x,B (-x)=B x) (ae:∀ x,A (-x)=A x)
    (ij:IntegrableOn (fun x=>|B x| *(1+x)) (Ioi 0))
    (iv:IntegrableOn (fun x=>|A x| *(1+x)^3) (Ioi 0))
    (ac:∀ a b,AbsolutelyContinuousOnInterval f a b)
    (ad:∀ a b,AbsolutelyContinuousOnInterval (deriv f) a b)
    (gi:MemLp (deriv (deriv f)) 2 volume) :
    Integrable (fun x=>W x*(deriv (deriv f) x)^2) ∧
    Integrable (fun x=>B x*(deriv f x)^2) ∧ Integrable (fun x=>A x*(f x)^2) := by
  let E:=∫ x,(deriv (deriv f) x)^2
  let N:=(f 0)^2+(deriv f 0)^2+E
  have E0:0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  have N0:0≤N:=by dsimp only [N];positivity
  have iw:=gi.integrable_sq
  have IB:=even_full_moment B 1 be (by simpa using ij)
  have IA:=even_full_moment A 3 ae iv
  have F0:=reverse_joint_full_free_traces f ac ad iw
  have slope (x:ℝ): (deriv f x)^2≤2*(1+|x|)*N := by
    let l:=min x 0;let u:=max x 0
    have lu:l≤u:=(min_le_left x 0).trans (le_max_left ..)
    have C:=reverse_joint_core_distance_traces f (show 0∈Icc l u from ⟨min_le_right ..,le_max_right ..⟩)
      (ac l u) (ad l u) iw.intervalIntegrable x ⟨min_le_left ..,le_max_left ..⟩
    have sub : (∫ y in l..u,(deriv (deriv f) y)^2)≤E := by
      rw [intervalIntegral.integral_of_le lu]
      exact setIntegral_le_integral iw (ae_of_all _ (fun _=>sq_nonneg _))
    dsimp only [N];simp only [sub_zero] at C
    nlinarith only [C.1,mul_le_mul_of_nonneg_left sub (abs_nonneg x),sq_nonneg (f 0),sq_nonneg (deriv f 0),
      E0,mul_nonneg (abs_nonneg x) (sq_nonneg (f 0)),mul_nonneg (abs_nonneg x) (sq_nonneg (deriv f 0))]
  refine ⟨?_,?_,?_⟩
  · apply (iw.norm.const_mul 362).mono' (wm.mul ((measurable_deriv _).pow_const 2)).aestronglyMeasurable
    filter_upwards with x
    change ‖W x*(deriv (deriv f) x)^2‖≤362*‖(deriv (deriv f) x)^2‖
    simp only [Real.norm_eq_abs,abs_mul];exact mul_le_mul_of_nonneg_right (cap x) (abs_nonneg _)
  · apply (IB.mul_const (2*N)).mono' (bm.mul ((measurable_deriv _).pow_const 2)).aestronglyMeasurable
    filter_upwards with x
    change ‖B x*(deriv f x)^2‖≤(|B x| *(1+|x|)^1)*(2*N)
    simp only [Real.norm_eq_abs,abs_mul,abs_pow,sq_abs,pow_one]
    calc _≤|B x| *(2*(1+|x|)*N):=mul_le_mul_of_nonneg_left (slope x) (abs_nonneg _)
         _ = _ := by ring
  · apply (IA.mul_const (8*N)).mono' (am.mul ((ac_continuous f ac).measurable.pow_const 2)).aestronglyMeasurable
    filter_upwards with x
    change ‖A x*(f x)^2‖≤(|A x| *(1+|x|)^3)*(8*N)
    simp only [Real.norm_eq_abs,abs_mul,abs_pow,sq_abs]
    have k : (f x)^2≤8*(1+|x|)^3*N := by
      have m : 1+|x|^3≤(1+|x|)^3 := by nlinarith only [abs_nonneg x,sq_nonneg |x|]
      nlinarith only [F0 x,mul_le_mul_of_nonneg_right m N0,sq_nonneg (deriv f x)]
    calc _ ≤ |A x| *(8*(1+|x|)^3*N):=mul_le_mul_of_nonneg_left k (abs_nonneg _)
         _ = _ := by ring

end KS.Stability.RitzModeLedger
