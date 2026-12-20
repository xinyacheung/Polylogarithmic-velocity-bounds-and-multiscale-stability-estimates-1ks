import KS.Stability.Estimates.ShellTimeCauchy
import KS.Stability.Localization.InteractionPairPrices
open Set MeasureTheory Filter
namespace KS.Stability
/-- Both untranslated and translated integrals are paid on one finite
extended spatial box, without a periodic extension or a global norm. -/
theorem local_shifted_nonnegative (f : ℝ→ℝ) (cf : Continuous f) (nf : ∀ x,0≤f x)
    {a b l h ℓ : ℝ} (ab : a≤b) (la : l≤a) (bh : b≤h) (la' : l≤a+ℓ) (bh' : b+ℓ≤h) :
    (∫ x in a..b,f x+f (x+ℓ))≤2*(∫ x in l..h,f x) := by
  have B := intervalIntegral.integral_mono_interval (μ:=volume) (f:=f) la ab bh (Eventually.of_forall nf) (cf.intervalIntegrable _ _)
  have shifted := intervalIntegral.integral_mono_interval (μ:=volume) (f:=f) la' (by linarith only [ab]) bh' (Eventually.of_forall nf) (cf.intervalIntegrable _ _)
  have ct : Continuous (fun x : ℝ => f (x+ℓ)) := cf.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (cf.intervalIntegrable _ _) (ct.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right]
  linarith only [B,shifted]
theorem local_shifted_pair_square (f : ℝ→ℝ) (cf : Continuous f)
    {a b l h ℓ : ℝ} (ab : a≤b) (la : l≤a) (bh : b≤h) (la' : l≤a+ℓ) (bh' : b+ℓ≤h) :
    (∫ x in a..b,(|f (x+ℓ)|+|f x|)^2)≤4*(∫ x in l..h,(f x)^2) := by
  let z := fun x => |f (x+ℓ)|+|f x|
  have cz : Continuous z := (cf.comp (continuous_id.add continuous_const)).abs.add cf.abs
  let F := fun x => (f x)^2
  have cF : Continuous F := cf.pow 2
  have c : Continuous (fun x : ℝ => F x+F (x+ℓ)) := cF.add (cF.comp (continuous_id.add continuous_const))
  have p := intervalIntegral.integral_mono_on (μ:=volume) ab ((cz.pow 2).intervalIntegrable _ _) ((c.intervalIntegrable _ _).const_mul 2)
    (fun x _ => by
      change (|f (x+ℓ)|+|f x|)^2≤2*((f x)^2+(f (x+ℓ))^2)
      nlinarith only [sq_nonneg (|f (x+ℓ)|-|f x|),sq_abs (f x),sq_abs (f (x+ℓ))])
  rw [intervalIntegral.integral_const_mul] at p
  have E := local_shifted_nonnegative F cF (fun x => sq_nonneg _) ab la bh la' bh'
  change (∫ x in a..b,(z x)^2)≤4*(∫ x in l..h,F x)
  change (∫ x in a..b,(z x)^2)≤2*(∫ x in a..b,F x+F (x+ℓ)) at p
  exact p.trans ((mul_le_mul_of_nonneg_left E (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
theorem local_shifted_pair_product (f g : ℝ→ℝ) (cf : Continuous f) (cg : Continuous g)
    {a b l h ℓ : ℝ} (ab : a≤b) (la : l≤a) (bh : b≤h) (la' : l≤a+ℓ) (bh' : b+ℓ≤h) :
    let F := fun x => |f (x+ℓ)|+|f x|
    let G := fun x => |g (x+ℓ)|+|g x|
    (∫ x in a..b,F x*G x)≤4*Real.sqrt (∫ x in l..h,(f x)^2)*Real.sqrt (∫ x in l..h,(g x)^2) := by
  intro F G
  let μ := volume.restrict (Ioc a b)
  have cF : Continuous F := (cf.comp (continuous_id.add continuous_const)).abs.add cf.abs
  have cG : Continuous G := (cg.comp (continuous_id.add continuous_const)).abs.add cg.abs
  have ip (v : ℝ→ℝ) (hv : Continuous v) : MemLp v 2 μ :=
    (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr
      (((hv.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have f0 : ∀ x,0≤F x := fun x => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have g0 : ∀ x,0≤G x := fun x => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have p := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two (Eventually.of_forall f0)
    (Eventually.of_forall g0) (by simpa using ip F cF) (by simpa using ip G cG)
  have C : (∫ x in a..b,F x*G x)≤Real.sqrt (∫ x in a..b,(F x)^2)*Real.sqrt (∫ x in a..b,(G x)^2) := by
    simpa [intervalIntegral.integral_of_le ab,Real.sqrt_eq_rpow,μ] using p
  have small (v : ℝ→ℝ) (cv : Continuous v) :
      Real.sqrt (∫ x in a..b,(|v (x+ℓ)|+|v x|)^2)≤2*Real.sqrt (∫ x in l..h,(v x)^2) := by
    have H := Real.sqrt_le_sqrt (local_shifted_pair_square v cv ab la bh la' bh')
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]] at H
  exact C.trans ((mul_le_mul (small f cf) (small g cg) (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))
end KS.Stability