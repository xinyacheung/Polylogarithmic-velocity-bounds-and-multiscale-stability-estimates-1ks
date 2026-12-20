import KS.Stability.Estimates.ShellTimeCauchy
import KS.Stability.FiniteIntervals.HLJointSlowJet
open Set MeasureTheory
namespace KS.Stability
/-- Local L² interpolation on a finite doubled interval. Only the
instantaneous local mass and the local second derivative enter. -/
theorem local_first_jet_interpolation (u w : ℝ → ℝ) (su : ContDiff ℝ 2 u) (sw : ContDiff ℝ 2 w)
    {a b C : ℝ} (ab : a≤b) (bound : ∀ x∈Icc a b, |w x|≤1 ∧ |deriv (deriv w) x|≤C)
    (wa : w a=0) (wb : w b=0) (da : deriv w a=0) (db : deriv w b=0) :
    (∫ x in a..b,w x*(deriv u x)^2)≤
      Real.sqrt (∫ x in a..b,(u x)^2)*Real.sqrt (∫ x in a..b,(deriv (deriv u) x)^2)+
      (C/2)*(∫ x in a..b,(u x)^2) := by
  let v := deriv u
  let j := deriv v
  let z := deriv w
  let k := deriv z
  have vC : ContDiff ℝ 1 v := su.deriv'
  have zC : ContDiff ℝ 1 z := sw.deriv'
  have jc : Continuous j := vC.continuous_deriv (by norm_num)
  have kc : Continuous k := zC.continuous_deriv (by norm_num)
  let F := fun x => w x*u x*v x-z x*(u x)^2/2
  let J := fun x => w x*(v x)^2+w x*u x*j x-k x*(u x)^2/2
  have dF (x : ℝ) : HasDerivAt F (J x) x := by
    have wh := (sw.differentiable (by norm_num) x).hasDerivAt
    have uh := (su.differentiable (by norm_num) x).hasDerivAt
    have vh := (vC.differentiable (by norm_num) x).hasDerivAt
    have zh := (zC.differentiable (by norm_num) x).hasDerivAt
    convert (((wh.mul uh).mul vh).sub ((zh.mul (uh.pow 2)).div_const 2)) using 1
    simp only [J,v,j,k,z,Pi.mul_apply,Pi.pow_apply]; ring
  have cJ : Continuous J := (((sw.continuous.mul (vC.continuous.pow 2)).add ((sw.continuous.mul su.continuous).mul jc)).sub
    ((kc.mul (su.continuous.pow 2)).div_const 2))
  have J₀ : (∫ x in a..b,J x)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dF x) (cJ.intervalIntegrable _ _)]
    simp [F,z,wa,wb,da,db]
  let μ := volume.restrict (Ioc a b)
  have I (f : ℝ → ℝ) (cf : Continuous f) : Integrable f μ :=
    (cf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have N (f : ℝ → ℝ) (cf : Continuous f) : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq cf.aestronglyMeasurable).mpr (I _ (cf.pow 2))
  have ae : ∀ᵐ x ∂μ,x∈Icc a b := (ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h
  let S := fun x => w x*u x*j x
  have cs : Continuous S := (sw.continuous.mul su.continuous).mul jc
  have G := shell_time_cauchy μ S (fun x => |u x|) (fun x => |j x|) 1 zero_le_one (I _ cs)
    (N _ su.continuous.abs) (N _ jc.abs) (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (ae.mono fun x hx => by
      change |w x*u x*j x|≤1*(|u x| * |j x|)
      rw [abs_mul,abs_mul,one_mul,mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (bound x hx).1)
  simp only [one_mul,sq_abs] at G
  let K := fun x => k x*(u x)^2/2
  have cK : Continuous K := (kc.mul (su.continuous.pow 2)).div_const 2
  have pay : (∫ x,K x ∂μ)≤(C/2)*(∫ x,(u x)^2 ∂μ) := by
    rw [←integral_const_mul]
    apply integral_mono_ae (I _ cK) ((I _ (su.continuous.pow 2)).const_mul _)
    apply ae.mono; intro x hx
    have bd := (le_abs_self (k x)).trans (bound x hx).2
    change k x*(u x)^2/2≤C/2*(u x)^2; linarith only [mul_le_mul_of_nonneg_right bd (sq_nonneg (u x))]
  simp only [intervalIntegral.integral_of_le ab] at J₀ ⊢
  let X := fun x => w x*(v x)^2
  have cX : Continuous X := sw.continuous.mul (vC.continuous.pow 2)
  change (∫ x,(X x+S x)-K x ∂μ)=0 at J₀
  have L := integral_sub ((I _ cX).add (I _ cs)) (I _ cK)
  simp only [Pi.add_apply] at L
  rw [L,integral_add (I _ cX) (I _ cs)] at J₀
  change (∫ x,X x ∂μ)≤Real.sqrt (∫ x,(u x)^2 ∂μ)*Real.sqrt (∫ x,(j x)^2 ∂μ)+(C/2)*(∫ x,(u x)^2 ∂μ)
  linarith only [J₀,pay,(neg_le_abs _).trans G]
end KS.Stability

