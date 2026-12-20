import KS.Stability.Ritz.RowFlux
import KS.Stability.Ritz.ProjectorMesh
import KS.Stability.Ritz.CrossHilbertSchmidt
open Set MeasureTheory Filter
namespace KS.Stability
/-- The measured Schur-kernel cross term on a retained finite grid costs
at most h/2 times its true derivative Hilbert--Schmidt norm, with an
arbitrary projected test P and a genuine cellwise zero-integral input g. -/
theorem shock_ritz_finite_cross (T0 T1 D TV g P : ℝ→ℝ) (N : ℕ) {h : ℝ} (hp : 0<h) :
    let L:=(N:ℝ)*h
    let μ:=volume.restrict (Ioc (0:ℝ) L)
    let _G:=fun s=>∫ x in (0:ℝ)..s,g x
    let K:=fun z : ℝ×ℝ=>shockRitzKernelGradient T1 D TV z.1 z.2
    AbsolutelyContinuousOnInterval T0 0 L → AbsolutelyContinuousOnInterval T1 0 L →
    (∀ s>0,HasDerivAt T0 (-(2*T1 s+D s)) s) → (∀ s>0,HasDerivAt T1 (-TV s) s) →
    IntervalIntegrable g volume 0 L → IntervalIntegrable (fun x=>(g x)^2) volume 0 L →
    (∀ i<N,(∫ s in (i:ℝ)*h..((i:ℝ)+1)*h,g s)=0) → MemLp K 2 (μ.prod μ) → MemLp P 2 μ →
    |∫ t,P t*(∫ s,shockRitzKernel T0 T1 s t*g s ∂μ) ∂μ|≤
      (h/2)*Real.sqrt (∫ z:ℝ×ℝ,(K z)^2 ∂μ.prod μ)*Real.sqrt (∫ s,(g s)^2 ∂μ)*Real.sqrt (∫ s,(P s)^2 ∂μ) := by
  intro L μ G K a0 a1 d0 d1 i1 i2 zero km pm
  have lp : 0≤L:=by dsimp only [L];positivity
  have mesh:=shock_ritz_projector_mesh g N hp i1 i2 zero
  have endG:=mesh.1 N le_rfl
  change (∫ s in (0:ℝ)..L,g s)=0 at endG
  have cG : ContinuousOn G (uIcc 0 L):=intervalIntegral.continuousOn_primitive_interval' i1 left_mem_uIcc
  have iG : IntegrableOn (fun s=>(G s)^2) (Ioc 0 L):=((intervalIntegrable_iff_integrableOn_Ioc_of_le lp).mp ((cG.pow 2).intervalIntegrable))
  have gmem : MemLp G 2 μ:=by
    apply (memLp_two_iff_integrable_sq ?_).mpr iG
    exact (cG.mono (by rw [uIcc_of_le lp];exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have pair : MemLp (fun z:ℝ×ℝ=>G z.1*P z.2) 2 (μ.prod μ):=by
    apply (memLp_two_iff_integrable_sq (gmem.aestronglyMeasurable.comp_fst.mul pm.aestronglyMeasurable.comp_snd)).mpr
    simpa only [Pi.mul_apply,mul_pow] using gmem.integrable_sq.mul_prod pm.integrable_sq
  have prodI:=memLp_one_iff_integrable.mp (km.fun_mul (r:=1) pair)
  have flux : (∫ t,P t*(∫ s,shockRitzKernel T0 T1 s t*g s ∂μ) ∂μ)=
      -(∫ z:ℝ×ℝ,K z*(G z.1*P z.2) ∂μ.prod μ):=by
    rw [integral_prod_symm _ prodI,←integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=L))] with t ht
    have H:=shock_ritz_row_flux T0 T1 D TV g ⟨ht.1.le,ht.2⟩ a0 a1 d0 d1 i1 endG
    change (∫ s in (0:ℝ)..L,shockRitzKernel T0 T1 s t*g s)= -(∫ s in (0:ℝ)..L,K (s,t)*G s) at H
    simp only [intervalIntegral.integral_of_le lp] at H
    change (∫ s,shockRitzKernel T0 T1 s t*g s ∂μ)= -(∫ s,K (s,t)*G s ∂μ) at H
    rw [H]
    simp only [←mul_assoc,integral_mul_const];ring
  have energy:=mesh.2
  rw [intervalIntegral.integral_of_le lp,intervalIntegral.integral_of_le lp] at energy
  change (∫ s,(G s)^2 ∂μ)≤(h/2)^2*(∫ s,(g s)^2 ∂μ) at energy
  have estimate:=Real.sqrt_le_sqrt energy
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤h/2)] at estimate
  rw [flux,abs_neg]
  apply (shock_ritz_cross_hilbert_schmidt μ K G P km gmem pm).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left estimate (Real.sqrt_nonneg _)).trans_eq (by ring)
end KS.Stability
