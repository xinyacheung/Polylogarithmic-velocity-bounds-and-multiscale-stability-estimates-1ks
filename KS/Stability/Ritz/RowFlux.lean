import KS.Stability.Ritz.KernelGradient
import KS.Stability.Ritz.ProjectorFlux
open Set MeasureTheory Filter
namespace KS.Stability
/-- The diagonal trace from the two actual triangle formulas cancels.
Neither the complementary curvature nor its primitive needs to vanish on
that interior interface. -/
theorem shock_ritz_row_flux (T0 T1 D TV g : ℝ→ℝ) {L t : ℝ} (tm : t∈Icc 0 L)
    (ac0 : AbsolutelyContinuousOnInterval T0 0 L) (ac1 : AbsolutelyContinuousOnInterval T1 0 L)
    (d0 : ∀ s>0,HasDerivAt T0 (-(2*T1 s+D s)) s) (d1 : ∀ s>0,HasDerivAt T1 (-TV s) s)
    (gi : IntervalIntegrable g volume 0 L) (zero : (∫ s in (0:ℝ)..L,g s)=0) :
    let G:=fun s=>∫ u in (0:ℝ)..s,g u
    (∫ s in (0:ℝ)..L,shockRitzKernel T0 T1 s t*g s)=
      -(∫ s in (0:ℝ)..L,shockRitzKernelGradient T1 D TV s t*G s) := by
  intro G
  let A:=fun s=>T0 t+(t-s)*T1 t
  let B:=fun s=>T0 s+(s-t)*T1 s
  have lp:=tm.1.trans tm.2
  have IA : uIcc (0:ℝ) t⊆uIcc 0 L:=by rw [uIcc_of_le tm.1,uIcc_of_le lp];exact Icc_subset_Icc le_rfl tm.2
  have IB : uIcc t L⊆uIcc 0 L:=by rw [uIcc_of_le tm.2,uIcc_of_le lp];exact Icc_subset_Icc tm.1 le_rfl
  have aA : AbsolutelyContinuousOnInterval A 0 t:=(show ContDiff ℝ 1 A by dsimp only [A];fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have b1 : AbsolutelyContinuousOnInterval (fun s:ℝ=>s-t) 0 L:=(show ContDiff ℝ 1 (fun s:ℝ=>s-t) from contDiff_id.sub contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  have aB : AbsolutelyContinuousOnInterval B t L:=((ac0.fun_add (b1.fun_mul ac1)).mono IB)
  have acG : AbsolutelyContinuousOnInterval G 0 L:=gi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have A0:=aA.integral_mul_deriv_eq_deriv_mul (acG.mono IA)
  have B0:=aB.integral_mul_deriv_eq_deriv_mul (acG.mono IB)
  have Gl : G L=0:=zero
  have G0 : G 0=0:=by simp [G]
  rw [G0,mul_zero,sub_zero] at A0
  rw [Gl,mul_zero,zero_sub] at B0
  have dg : ∀ᵐ s,s∈uIoc 0 L → deriv G s=g s:=by
    filter_upwards [gi.ae_hasDerivAt_integral] with s h hs;exact (h (uIoc_subset_uIcc hs) _ left_mem_uIcc).deriv
  have a (s) (hs : s∈Ioc 0 t) : shockRitzKernel T0 T1 s t=A s:=ite_eq_left hs.2
  have b (s) (hs : s∈Ioc t L) : shockRitzKernel T0 T1 s t=B s:=ite_eq_right (not_le.mpr hs.1)
  have dA (s) (hs : s∈Ioc 0 t) : shockRitzKernelGradient T1 D TV s t=deriv A s:=by
    rw [shockRitzKernelGradient,ite_eq_left hs.2]
    simpa only [A,id_eq,neg_one_mul] using ((((hasDerivAt_id s).const_sub t).mul_const (T1 t)).const_add (T0 t)).deriv.symm
  have dB (s) (hs : s∈Ioc t L) : shockRitzKernelGradient T1 D TV s t=deriv B s:=by
    have sp:=tm.1.trans_lt hs.1
    have dd:=(d0 s sp).add (((hasDerivAt_id s).sub_const t).mul (d1 s sp))
    rw [shockRitzKernelGradient,ite_eq_right (not_le.mpr hs.1)]
    change HasDerivAt B _ s at dd
    rw [dd.deriv];dsimp only [id_eq];ring
  have part (a b : ℝ) (ab : a≤b) (cover : Ioc a b⊆Ioc 0 L) (K : ℝ→ℝ)
      (ak : AbsolutelyContinuousOnInterval K a b) (ag : AbsolutelyContinuousOnInterval G a b)
      (val : ∀ s∈Ioc a b,shockRitzKernel T0 T1 s t=K s)
      (grad : ∀ s∈Ioc a b,shockRitzKernelGradient T1 D TV s t=deriv K s) :
      IntervalIntegrable (fun s=>shockRitzKernel T0 T1 s t*g s) volume a b ∧
      IntervalIntegrable (fun s=>shockRitzKernelGradient T1 D TV s t*G s) volume a b ∧
      (∫ s in a..b,shockRitzKernel T0 T1 s t*g s)=∫ s in a..b,K s*deriv G s ∧
      (∫ s in a..b,shockRitzKernelGradient T1 D TV s t*G s)=∫ s in a..b,deriv K s*G s:=by
    have ga : (fun s=>shockRitzKernel T0 T1 s t*g s)=ᵐ[volume.restrict (uIoc a b)] (fun s=>K s*deriv G s):=by
      rw [uIoc_of_le ab];filter_upwards [ae_restrict_of_ae dg,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s h hs
      rw [val s hs,h (by rw [uIoc_of_le lp];exact cover hs)]
    have gb : (fun s=>shockRitzKernelGradient T1 D TV s t*G s)=ᵐ[volume.restrict (uIoc a b)] (fun s=>deriv K s*G s):=by
      rw [uIoc_of_le ab];filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs;rw [grad s hs]
    exact ⟨(ag.intervalIntegrable_deriv.continuousOn_mul ak.continuousOn).congr_ae ga.symm,
      (ak.intervalIntegrable_deriv.mul_continuousOn ag.continuousOn).congr_ae gb.symm,
      intervalIntegral.integral_congr_ae_restrict ga,intervalIntegral.integral_congr_ae_restrict gb⟩
  obtain ⟨iA,jA,vA,wA⟩:=part 0 t tm.1 (Ioc_subset_Ioc le_rfl tm.2) A aA (acG.mono IA) a dA
  obtain ⟨iB,jB,vB,wB⟩:=part t L tm.2 (Ioc_subset_Ioc tm.1 le_rfl) B aB (acG.mono IB) b dB
  have meet : A t=B t:=by simp [A,B]
  rw [←intervalIntegral.integral_add_adjacent_intervals iA iB,←intervalIntegral.integral_add_adjacent_intervals jA jB,vA,vB,wA,wB,A0,B0,meet]
  ring
end KS.Stability
