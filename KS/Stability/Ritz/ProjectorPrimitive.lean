import KS.Stability.Estimates.ReferenceCoreFreeTraces
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Set MeasureTheory
namespace KS.Stability
/-- Each complementary cell test has zero integral. Both endpoints of its
primitive therefore vanish and its exact finite-interval L² price is at
most h/2. This applies to L² representatives without smoothness. -/
theorem shock_ritz_projector_primitive (g : ℝ→ℝ) {a b : ℝ} (ab : a≤b)
    (i1 : IntervalIntegrable g volume a b) (i2 : IntervalIntegrable (fun s=>(g s)^2) volume a b)
    (zero : (∫ s in a..b,g s)=0) :
    let G:=fun x=>∫ s in a..x,g s
    let E:=∫ s in a..b,(g s)^2
    (∫ x in a..b,(G x)^2)≤((b-a)/2)^2*E := by
  intro G E
  let c:=(a+b)/2
  have ac : a≤c:=by dsimp only [c];linarith
  have cb : c≤b:=by dsimp only [c];linarith
  have cG : ContinuousOn G (uIcc a b):=intervalIntegral.continuousOn_primitive_interval' i1 left_mem_uIcc
  have ig : IntervalIntegrable (fun x=>(G x)^2) volume a b:=(cG.pow 2).intervalIntegrable
  have incl {l u : ℝ} (l0 : a≤l) (lu : l≤u) (u0 : u≤b) : uIcc l u⊆uIcc a b:=by
    rw [uIcc_of_le lu,uIcc_of_le ab];exact Icc_subset_Icc l0 u0
  have small {l u : ℝ} (l0 : a≤l) (lu : l≤u) (u0 : u≤b) :
      (∫ s in l..u,g s)^2≤(u-l)*E:=by
    have cs:=reference_interval_l1_sq g lu (i1.mono_set (incl l0 lu u0)) (i2.mono_set (incl l0 lu u0))
    have less : |∫ s in l..u,g s|≤∫ s in l..u,|g s|:=by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm lu (f:=g)
    have sq:=pow_le_pow_left₀ (abs_nonneg _) less 2
    rw [sq_abs] at sq
    exact (sq.trans cs).trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval l0 lu u0 (.of_forall fun _=>sq_nonneg _) i2) (sub_nonneg.mpr lu))
  have p :=ig.mono_set (incl le_rfl ac cb)
  have q :=ig.mono_set (incl ac cb le_rfl)
  have up : (∫ x in a..c,(G x)^2)≤∫ x in a..c,(x-a)*E:=
    intervalIntegral.integral_mono_on ac p (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable ..)
      (fun x hx=>small le_rfl hx.1 (hx.2.trans cb))
  have down : (∫ x in c..b,(G x)^2)≤∫ x in c..b,(b-x)*E:=by
    apply intervalIntegral.integral_mono_on cb q (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable ..)
    intro x hx
    have ax:=ac.trans hx.1
    have add:=intervalIntegral.integral_add_adjacent_intervals (i1.mono_set (incl le_rfl ax hx.2)) (i1.mono_set (incl ax hx.2 le_rfl))
    have rev : G x= -(∫ s in x..b,g s):=by change (∫ s in a..x,g s)=_;linarith only [add,zero]
    rw [rev,even_two.neg_pow];exact small ax hx.2 le_rfl
  rw [←intervalIntegral.integral_add_adjacent_intervals p q]
  apply (add_le_add up down).trans_eq
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (f:=fun x:ℝ=>x) (g:=fun _=>a) (continuous_id.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_sub (f:=fun _:ℝ=>b) (g:=fun x=>x) intervalIntegrable_const (continuous_id.intervalIntegrable ..)]
  simp only [integral_id,intervalIntegral.integral_const,smul_eq_mul,c];ring
/-- A lower Ritz bound 47/50 pays for using h/2 throughout the
continuous complement instead of the sharp h/π. -/
theorem shock_ritz_relaxed_margins {ρ δ ξ κ η : ℝ} (ritz : ρ≤47/50) (raw : δ≤0.005333)
    (cross0 : 0≤ξ) (cross : ξ≤1.6*0.005547) (comp : κ≤1.6^2*0.1) (num : η≤0.0001) :
    (0.03:ℝ)≤0.62*(1-ρ)-η-δ-4*ξ^2 ∧ (0.03:ℝ)≤0.62-κ-δ-1/4 := by
  have s:=mul_nonneg (sub_nonneg.mpr cross) (show 0≤1.6*0.005547+ξ by linarith)
  constructor <;> nlinarith
end KS.Stability