import KS.Stability.Clamped.ReverseCompactAffineTilt
import KS.Stability.Clamped.ReverseMovingTiltNormalization
import KS.Stability.Clamped.ReverseMovingTiltSlice
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
  (W : ReverseClampedEvolution φ hφ s l d v e M f)
theorem reverse_physical_tilt_energy (hs : 0<s) (hd : ∀ t,0<d t)
    (u κ k A C : ℝ) (hk : 1≤k) (hκ : |κ|≤k) (hwidth : ∀ t : TimeInterval T,C+(-κ*e)*t.val=κ*d (timeReverse T t))
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val)-u|≤k^3) :
    let B := -κ*(v-u)
    let D := -κ*e
    let θ := projIcc 0 T.val T.property
    let E := fun r => ‖reverseAffineTiltState W A B C D r‖^2
    let diss := fun r => (d (timeReverse T (θ r)))⁻¹^4*‖reverseAffineTiltCurvature W A B C D r‖^2
    ∀ a h,0≤a → a≤h → h<T.val → E h-E a+(∫ r in a..h,diss r)≤128*k^4*(∫ r in a..h,E r) := by
  intro B D θ E diss
  obtain ⟨b,c,hc⟩ := reverse_lower_coefficients φ hφ s hs l d hd v e
  let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t)) b c) W.ageCurvature
  let q := fun r => restrictTriple (affineTimeTest (2*A) (2*B) (2*C) (2*D) r)
  let w := fun r => restrictTriple (affineTimeTestD (2*A) (2*B) (2*C) (2*D) r)
  let J := fun r => reverseTestRate W F r (q r)+reverseTestEnergy W r (w r)
  have gd := reverse_affine_tilt_graph_data W hs hd A B C D
  have slice := reverse_actual_moving_tilt_slice W hd b c hc u κ k hk hκ hU
  have info (r : ℝ) (hr : r∈Icc 0 T.val) :
      reverseTestEnergy W r (q r)=E r ∧
      J r=Real.exp (2*A+2*B*r)*(2*inner ℝ (F r) (cellExp (2*(κ*d (timeReverse T (θ r)))) (W.ageCurvature r)+
        (4*(κ*d (timeReverse T (θ r)))) • cellExp (2*(κ*d (timeReverse T (θ r)))) (cellVolterra (W.ageCurvature r))+
        (4*(κ*d (timeReverse T (θ r)))^2) • cellExp (2*(κ*d (timeReverse T (θ r)))) (W.agePath (θ r)))+
        inner ℝ (W.agePath (θ r)) (cellMulC (⟨fun y => (-2*κ*(v+e*y-u))*Real.exp ((2*(κ*d (timeReverse T (θ r))))*y),by fun_prop⟩) (W.agePath (θ r)))) := by
    have ht : (θ r).val=r := congrArg Subtype.val (projIcc_of_mem T.property hr)
    have hβ : C+D*r=κ*d (timeReverse T (θ r)) := by simpa only [ht,D] using hwidth (θ r)
    have H := reverse_moving_tilt_normalization W F (2*A) (2*B) (2*C) (2*D) r (κ*d (timeReverse T (θ r))) κ u
      (by linarith only [hβ]) (by dsimp [B]; ring) (by dsimp [D]; ring)
    refine ⟨H.1.trans ?_,H.2⟩
    change _=‖reverseAffineTiltState W A B C D r‖^2
    rw [(reverse_affine_tilt_factor W A B C D r).1]
    change _=‖Real.exp (A+B*(θ r).val) • cellExp (C+D*(θ r).val) (W.agePath (θ r))‖^2
    rw [ht,hβ,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,
      show 2*A+2*B*r=(A+B*r)+(A+B*r) by ring,Real.exp_add,pow_two (Real.exp _)]
  have row : ∀ᵐ r ∂timeMeasure T,J r+diss r≤128*k^4*E r := by
    filter_upwards [slice,ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T.val))] with r hS hr
    have hi := mem_Icc_of_Ioc hr
    have ht : (θ r).val=r := congrArg Subtype.val (projIcc_of_mem T.property hi)
    have hβ := hwidth (θ r)
    change C+D*(θ r).val=κ*d (timeReverse T (θ r)) at hβ
    have hfac := reverse_affine_tilt_factor W A B C D r
    have hmul := mul_le_mul_of_nonneg_left hS (Real.exp_pos (2*A+2*B*r)).le
    rw [(info r hi).2]
    dsimp only [E,diss]
    rw [hfac.1,hfac.2]
    change C+D*(projIcc 0 T.val T.property r).val=_ at hβ
    rw [hβ]
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow]
    dsimp only [θ] at ht
    rw [ht]
    rw [show 2*A+2*B*r=(A+B*r)+(A+B*r) by ring,Real.exp_add] at hmul ⊢
    simp only [mul_pow] at hmul
    dsimp only [θ,F]
    convert hmul using 1 <;> ring
  intro a h ha hah hh
  have sub : Ioc a h ⊆ Ioc (0:ℝ) T.val := fun _ hr => ⟨ha.trans_lt hr.1,hr.2.trans hh.le⟩
  have μle := Measure.restrict_mono_set (μ := volume) sub
  have JI : IntegrableOn J (Ioc a h) := by
    have hF := (Lp.memLp F).mono_measure (Measure.restrict_le_self (s := Ioc (0:ℝ) T.val))
    obtain ⟨iE,iF⟩ := reverse_test_rows_integrable W F hF
    obtain ⟨cw,cq⟩ := affine_time_test_compact_jet (2*A) (2*B) (2*C) (2*D)
    have contq : Continuous q := continuous_iff_continuousAt.mpr fun r => (cq r).continuousAt
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hah).mp
      ((integrable_dual_test hah _ (iF.mono_measure μle) q contq).add
        (integrable_dual_test hah _ (iE.mono_measure μle) w cw))
  have DI := gd.2.2.mono_measure μle
  have EI := gd.2.1.mono_measure μle
  have H := integral_mono_ae (JI.add DI) (EI.const_mul (128*k^4)) (ae_mono μle row)
  simp only [Pi.add_apply] at H
  rw [integral_add JI DI,integral_const_mul] at H
  have eqn := reverse_affine_moving_weight W hs hd b c hc a h ha hah hh (2*A) (2*B) (2*C) (2*D)
  change reverseTestEnergy W h (q h)-reverseTestEnergy W a (q a)=∫ r in a..h,J r at eqn
  rw [(info h ⟨ha.trans hah,hh.le⟩).1,(info a ⟨ha,hah.trans hh.le⟩).1] at eqn
  rw [eqn,intervalIntegral.integral_of_le hah,intervalIntegral.integral_of_le hah,intervalIntegral.integral_of_le hah]
  exact H
end KS.Stability