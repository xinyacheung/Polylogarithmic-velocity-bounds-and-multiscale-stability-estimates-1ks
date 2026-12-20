import KS.Stability.Ritz.ProjectorFlux
import KS.Stability.Ritz.ProjectorMesh
import KS.Stability.Estimates.ShellTimeCauchy
open Set MeasureTheory Filter
namespace KS.Stability
private theorem schur_pair_bound {μ : Measure ℝ} {a b : ℝ→ℝ} (am : MemLp a 2 μ) (bm : MemLp b 2 μ) :
    |∫ s,a s*b s ∂μ|≤Real.sqrt (∫ s,(a s)^2 ∂μ)*Real.sqrt (∫ s,(b s)^2 ∂μ):=by
  have H:=shell_time_cauchy μ (fun s=>a s*b s) (fun s=>|a s|) (fun s=>|b s|) 1 zero_le_one
    (memLp_one_iff_integrable.mp (am.fun_mul (r:=1) bm)) am.norm bm.norm
    (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun _=>abs_nonneg _)
    (Eventually.of_forall fun _=>by simp [abs_mul])
  simpa only [one_mul,sq_abs] using H
/-- The rank term alone on a continuous cross block follows from the
actual integration-by-parts identity of the free-trace kernel. -/
theorem shock_ritz_finite_rank_cross (b g P : ℝ→ℝ) (N : ℕ) {h c : ℝ} (hp : 0<h) (cp : 0<c) :
    let L:=(N:ℝ)*h
    let μ:=volume.restrict (Ioc (0:ℝ) L)
    let norm:=fun (f:ℝ→ℝ)=>Real.sqrt (∫ s,(f s)^2 ∂μ)
    AbsolutelyContinuousOnInterval b 0 L → MemLp b 2 μ → MemLp (deriv b) 2 μ → MemLp P 2 μ →
    IntervalIntegrable g volume 0 L → IntervalIntegrable (fun x=>(g x)^2) volume 0 L →
    (∀ i<N,(∫ s in (i:ℝ)*h..((i:ℝ)+1)*h,g s)=0) →
    |(∫ s,b s*g s ∂μ)*(∫ s,b s*P s ∂μ)/c|≤(h/2)*(norm (deriv b)*norm b/c)*norm g*norm P:=by
  intro L μ norm ac bm dm pm i1 i2 zero
  let G:=fun s=>∫ x in (0:ℝ)..s,g x
  have lp : 0≤L:=by dsimp only [L];positivity
  have mesh:=shock_ritz_projector_mesh g N hp i1 i2 zero
  have endG:=mesh.1 N le_rfl
  change (∫ s in (0:ℝ)..L,g s)=0 at endG
  have flux:=shock_ritz_projector_flux b g ac i1 endG
  rw [intervalIntegral.integral_of_le lp,intervalIntegral.integral_of_le lp] at flux
  have cG : ContinuousOn G (uIcc 0 L):=intervalIntegral.continuousOn_primitive_interval' i1 left_mem_uIcc
  have gm : MemLp G 2 μ:=by
    apply (memLp_two_iff_integrable_sq ?_).mpr ((intervalIntegrable_iff_integrableOn_Ioc_of_le lp).mp ((cG.pow 2).intervalIntegrable))
    exact (cG.mono (by rw [uIcc_of_le lp];exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have E:=mesh.2
  rw [intervalIntegral.integral_of_le lp,intervalIntegral.integral_of_le lp] at E
  have Eg:=Real.sqrt_le_sqrt E
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤h/2)] at Eg
  change norm G≤(h/2)*norm g at Eg
  change (∫ s,b s*g s ∂μ)= -(∫ s,deriv b s*G s ∂μ) at flux
  rw [abs_div,abs_of_pos cp,abs_mul,flux,abs_neg]
  have K:=mul_le_mul (schur_pair_bound dm gm) (schur_pair_bound bm pm) (abs_nonneg _) (by positivity)
  have pay:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Eg (show 0≤norm (deriv b) from Real.sqrt_nonneg _)) (show 0≤norm b*norm P by dsimp only [norm];positivity)
  change |∫ s,deriv b s*G s ∂μ| *|∫ s,b s*P s ∂μ|≤(norm (deriv b)*norm G)*(norm b*norm P) at K
  exact (div_le_div_of_nonneg_right (K.trans pay) cp.le).trans_eq (by ring)
end KS.Stability