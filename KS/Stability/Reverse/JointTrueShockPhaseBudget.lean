import KS.Stability.ShockProfiles.ShootingActualWholeProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Set MeasureTheory Complex Metric
namespace KS.Stability

/-- Uniform height and L¹ step error of any of the true normalized
two-sided exponential tails, including the centre convention. -/
theorem reverse_joint_shock_phase_budget (Φ : ℝ→ℝ) (cf : Continuous Φ) (_centre : Φ 0=0)
    (tail : ∀ x,0≤x → |Φ x+1|≤6*Real.exp (-(1/3:ℝ)*x) ∧ |Φ (-x)-1|≤6*Real.exp (-(1/3:ℝ)*x)) :
    (∀ x,|Φ x|≤7) ∧ Integrable (fun y => |Φ y-(if y≤0 then 1 else -1)|) ∧
      (∫ y,|Φ y-(if y≤0 then 1 else -1)|)≤36 := by
  let F := fun y => |Φ y-(if y≤0 then 1 else -1)|
  have fm : Measurable F := by
    have m : Measurable (fun x : ℝ=>if x≤0 then (1:ℝ) else -1) := measurable_const.ite measurableSet_Iic measurable_const
    exact continuous_abs.measurable.comp (cf.measurable.sub m)
  have pos (x : ℝ) (hx : x∈Ioi 0) : F x≤6*Real.exp (-(1/3:ℝ)*x) := by
    change 0<x at hx
    simpa only [F,ite_eq_right (not_le.mpr hx),sub_neg_eq_add] using (tail x hx.le).1
  have neg (x : ℝ) (hx : x∈Iic 0) : F x≤6*Real.exp ((1/3:ℝ)*x) := by
    change x≤0 at hx
    have H := (tail (-x) (neg_nonneg.mpr hx)).2
    simpa only [F,ite_eq_left hx,neg_neg,neg_mul_neg] using H
  have cap (x : ℝ) : F x≤6 := by
    rcases le_or_gt x 0 with hx|hx
    · exact (neg x hx).trans (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hx)))
    · exact (pos x hx).trans (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hx.le)))
  have split (S : Set ℝ) (mS : MeasurableSet S) (k : ℝ)
      (fi : IntegrableOn (fun x : ℝ => Real.exp (k*x)) S)
      (bound : ∀ x∈S,F x≤6*Real.exp (k*x)) :
      IntegrableOn F S ∧ (∫ x in S,F x)≤6*∫ x in S,Real.exp (k*x) := by
    have fm' := fi.const_mul (6:ℝ)
    have cmp : ∀ᵐ x ∂(volume.restrict S),F x≤6*Real.exp (k*x) := by
      filter_upwards [ae_restrict_mem mS] with x hx; exact bound x hx
    have i : IntegrableOn F S := fm'.mono' fm.aestronglyMeasurable (by
      filter_upwards [cmp] with x hx; simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤F x from abs_nonneg _)] using hx)
    exact ⟨i,(integral_mono_ae i fm' cmp).trans_eq (integral_const_mul ..)⟩
  obtain ⟨pI,pB⟩ := split (Ioi 0) measurableSet_Ioi (-(1/3:ℝ)) (integrableOn_exp_mul_Ioi (by norm_num) 0) pos
  obtain ⟨nI,nB⟩ := split (Iic 0) measurableSet_Iic (1/3:ℝ) (integrableOn_exp_mul_Iic (by norm_num) 0) neg
  have all : Integrable F := by
    have u := nI.union pI
    rw [show Iic (0:ℝ)∪Ioi 0=univ by ext x; simp,integrableOn_univ] at u
    exact u
  refine ⟨?_,all,?_⟩
  · intro x
    have low := abs_le.mp (cap x)
    change -(6:ℝ)≤Φ x-(if x≤0 then 1 else -1) ∧ _ at low
    split_ifs at low <;> exact abs_le.mpr ⟨by linarith only [low.1],by linarith only [low.2]⟩
  · have total := integral_add_compl (s:=Iic (0:ℝ)) measurableSet_Iic all
    rw [compl_Iic] at total
    rw [integral_exp_mul_Ioi (by norm_num) 0] at pB
    rw [integral_exp_mul_Iic (by norm_num) 0] at nB
    norm_num at pB nB
    change (∫ y,F y)≤36
    linarith only [pB,nB,total]

open ShotIntegerCertificate in
/-- The selected odd shooting root realizes the two uniform phase inputs
Z=7 and I=36 for the actual small-viscosity KS wave. -/
theorem reverse_joint_true_shock_phase_budget {ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let u : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∃ p∈closedBall centerP (1/10^10:ℝ),
    let G:=fun (j : ℕ) (x : ℝ)=>(∑' n,shockSpatialLayer ε u (shotArg p) j n x).re
    let Φ:=shockExtend (-1) (fun x=> -1+G 0 x)
    G 0 0=1 ∧ G 2 0=0 ∧ Continuous Φ ∧ (∀ x,|Φ x|≤7) ∧ Integrable (fun y => |Φ y-(if y≤0 then 1 else -1)|) ∧
      (∫ y,|Φ y-(if y≤0 then 1 else -1)|)≤36 := by
  obtain ⟨r,rl,ru,rt,p,hp,h0,h2,wave,tail⟩ := actual_odd_shock_profile ep small
  refine ⟨r,rl,ru,rt,p,hp,?_⟩
  intro G Φ
  have cf : Continuous Φ := continuous_iff_continuousAt.mpr (fun x => (wave x).2.1.continuousAt)
  have center : -1+G 0 0=0 := by simpa [shockExtend] using h0
  have zero : G 2 0=0 := by simpa [shockExtend] using h2
  exact ⟨by linarith only [center],zero,cf,reverse_joint_shock_phase_budget Φ cf h0 tail⟩

end KS.Stability
