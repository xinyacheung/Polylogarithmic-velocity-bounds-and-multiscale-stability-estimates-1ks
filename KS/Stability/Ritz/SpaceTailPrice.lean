import KS.Stability.Ritz.SpaceEnvelope
import KS.Stability.Ritz.SpaceMoments
import KS.Stability.Ritz.FiniteHalfFields
open Set MeasureTheory Metric
namespace KS.Stability.RitzGram
open RitzFiniteFields

private theorem abs_moment (V:ℝ→ℝ) (vm:Measurable V) {a b d e L:ℝ} (Lp:0≤L)
    (bound:∀ x≥0,|V x|≤a*decay d x+b*decay e x) (j:ℕ)
    (Id:IntegrableOn (fun x:ℝ=>x^j*decay d x) (Ioi L))
    (Ie:IntegrableOn (fun x:ℝ=>x^j*decay e x) (Ioi L)) :
    IntegrableOn (fun x:ℝ=>|V x| *x^j) (Ioi L) ∧
    (∫ x in Ioi L,|V x| *x^j)≤a*(∫ x in Ioi L,x^j*decay d x)+b*(∫ x in Ioi L,x^j*decay e x):=by
  let f:=fun x:ℝ=>a*(x^j*decay d x)+b*(x^j*decay e x)
  have I:IntegrableOn f (Ioi L) volume:=(Id.const_mul a).add (Ie.const_mul b)
  have point:∀ᵐ x ∂volume.restrict (Ioi L),|V x| *x^j≤f x:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=L))] with x hx
    have xp:=Lp.trans (show L<x from hx).le
    exact (mul_le_mul_of_nonneg_right (bound x xp) (pow_nonneg xp j)).trans_eq (by dsimp only [f];ring)
  have J:IntegrableOn (fun x:ℝ=>|V x| *x^j) (Ioi L) volume:=by
    apply I.mono' ((continuous_abs.measurable.comp vm).mul (measurable_id.pow_const j)).aestronglyMeasurable
    filter_upwards [point,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=L))] with x h hx
    change ‖|V x| *x^j‖≤f x
    rwa [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (Lp.trans (show L<x from hx).le) j))]
  refine ⟨J,(integral_mono_ae J I point).trans_eq ?_⟩
  dsimp only [f];rw [integral_add (Id.const_mul a) (Ie.const_mul b),integral_const_mul,integral_const_mul]

theorem actual_space_moments {r ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ)) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let V:=field z (ritzPotentialModes ε z (shotArg p))
    let D:=field z (ritzSecondModes ε z (shotArg p))
    (∀ x>0,|D x|≤402) ∧ IntegrableOn (fun x=>|V x| *x) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ),|V x| *x)≤5800 ∧
      2*((∫ x in Ioi (32:ℝ),|V x| *(x^3/3))+(∫ x in Ioi (32:ℝ),|D x| *x))≤0.0028 := by
  intro z V D
  have E (x:ℝ) (xp:0≤x): |V x|≤(1/4)*decay (49/100) x+5500*decay (98/100) x ∧
    |D x|≤2*decay (49/100) x+400*decay (98/100) x:=potential_envelopes ep small rl ru rt hp x xp
  obtain ⟨vv,dd,_⟩:=finite_half_fields ε z (shotArg p) (by change 0<r/2;linarith) false
  have base {d:ℝ} (dp:0<d): IntegrableOn (fun x:ℝ=>x^1*decay d x) (Ioi 0) volume ∧
      (∫ x in Ioi (0:ℝ),x^1*decay d x)=1/d^2:=by
    simpa only [sub_zero,decay,mul_zero,Real.exp_zero,one_mul,factor,Nat.factorial_one,Nat.cast_one] using shifted_real 0 dp 1
  obtain ⟨vI,bound⟩:=abs_moment V vv.measurable (L:=0) le_rfl (fun x h=>(E x h).1) 1
    (base (d:=49/100) (by norm_num)).1 (base (d:=98/100) (by norm_num)).1
  have P (d:ℝ) (dp:0<d) (j:Fin 4):=finite_edge_moment dp j
  have mV:=(abs_moment V vv.measurable (L:=32) (by norm_num) (fun x h=>(E x h).1) 3
    (P (49/100) (by norm_num) 3).1 (P (98/100) (by norm_num) 3).1).2
  have mD:=(abs_moment D dd.measurable (L:=32) (by norm_num) (fun x h=>(E x h).2) 1
    (P (49/100) (by norm_num) 1).1 (P (98/100) (by norm_num) 1).1).2
  have J (d:ℝ) (dp:0<d) (j:Fin 4):
      (∫ x in Ioi (32:ℝ),x^j.val*decay d x)=decay d 32*shiftedPoly d j.val:=(P d dp j).2
  have J1 (d:ℝ) (dp:0<d):(∫ x in Ioi (32:ℝ),x^1*decay d x)=decay d 32*shiftedPoly d 1:=J _ dp 1
  have J3 (d:ℝ) (dp:0<d):(∫ x in Ioi (32:ℝ),x^3*decay d x)=decay d 32*shiftedPoly d 3:=J _ dp 3
  rw [J3 _ (by norm_num),J3 _ (by norm_num)] at mV
  rw [J1 _ (by norm_num),J1 _ (by norm_num)] at mD
  rw [(base (d:=49/100) (by norm_num)).2,(base (d:=98/100) (by norm_num)).2] at bound
  simp only [pow_one] at vI bound mD
  refine ⟨?_,vI,bound.trans (by norm_num),?_⟩
  · intro x hx
    have le (d:ℝ) (hp:0≤d):decay d x≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) hx.le)
    linarith only [(E x hx.le).2,le (49/100) (by norm_num),le (98/100) (by norm_num)]
  · have eq (x:ℝ):|V x| *(x^3/3)=(1/3:ℝ)*(|V x| *x^3):=by ring
    simp_rw [eq];rw [integral_const_mul]
    obtain ⟨s,t,_⟩:=edge_decay
    norm_num [shiftedPoly,factor,Nat.factorial] at mV mD
    linarith only [s,t,mV,mD]
end KS.Stability.RitzGram
