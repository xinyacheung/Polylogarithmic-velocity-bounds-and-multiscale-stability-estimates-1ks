import KS.Stability.Clamped.ReverseMovingMotherPhysical
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left width v e M : ℝ} {f : CellL2}
  (W : ReverseClampedEvolution φ hφ s (affineWall T left v)
    (affineWall T width e) v e M f)

/-- Both tilts consume the actual full-age graph once each; their summed
terminal costs remain explicit. -/
theorem reverse_moving_mother_age_with_endpoint (hs : 0<s)
    (hd : ∀ t,0<affineWall T width e t) (o₁ o₂ u κ k : ℝ)
    (hk : 1≤k) (hκ : |κ|≤k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (s+t.val)
      (affineWall T left v t+affineWall T width e t*y.val)-u|≤k^3) :
    let A₁ := κ*(left-o₁+(v-u)*T.val)
    let A₂ := -κ*(left-o₂+(v-u)*T.val)
    let B := -κ*(v-u)
    let C := κ*(width+e*T.val)
    let D := -κ*e
    let θ : ℝ → TimeInterval T := projIcc 0 T.val T.property
    let d := (affineWall T width e).comp (timeReverse T)
    let N := fun r => motherJetNorm
      (normalizedAffineTilt (C+D*(θ r).val) (-(A₁+B*(θ r).val)))
      (normalizedAffineTilt (-(C+D*(θ r).val)) (-(A₂-B*(θ r).val)))
      (d (θ r)) k (W.agePath (θ r)) (cellVolterra (W.ageCurvature r)) (W.ageCurvature r)
    (‖reverseAffineTiltState W A₁ B C D T.val‖^2+‖reverseAffineTiltState W A₂ (-B) (-C) (-D) T.val‖^2)+
      (∫ r,N r^2 ∂timeMeasure T)/78≤
      (‖Real.exp A₁ • cellExp C f‖^2+‖Real.exp A₂ • cellExp (-C) f‖^2)*
        Real.exp (129*k^4*T.val) := by
  intro A₁ A₂ B C D θ d N
  let X₁ := reverseAffineTiltState W A₁ B C D
  let Z₁ := reverseAffineTiltCurvature W A₁ B C D
  let X₂ := reverseAffineTiltState W A₂ (-B) (-C) (-D)
  let Z₂ := reverseAffineTiltCurvature W A₂ (-B) (-C) (-D)
  let G₁ := fun r => (d (θ r))⁻¹^4*‖Z₁ r‖^2+k^4*‖X₁ r‖^2
  let G₂ := fun r => (d (θ r))⁻¹^4*‖Z₂ r‖^2+k^4*‖X₂ r‖^2
  have gd₁ := reverse_affine_tilt_graph_data W hs hd A₁ B C D
  have gd₂ := reverse_affine_tilt_graph_data W hs hd A₂ (-B) (-C) (-D)
  have ig₁ : Integrable G₁ (timeMeasure T) := gd₁.2.2.add (gd₁.2.1.const_mul (k^4))
  have ig₂ : Integrable G₂ (timeMeasure T) := gd₂.2.2.add (gd₂.2.1.const_mul (k^4))
  have hm := reverse_moving_mother_measurable A₁ A₂ B C D k d
    (fun r => W.agePath (θ r)) (fun r => cellVolterra (W.ageCurvature r)) W.ageCurvature
    (reverse_age_path_memLp W) (time_volterra_memLp _ (Lp.memLp W.ageCurvature)) (Lp.memLp W.ageCurvature)
  have row : ∀ᵐ r ∂timeMeasure T,N r^2≤78*(G₁ r+G₂ r) := by
    filter_upwards [W.toCurvaturePath.zero_trace_jet] with r hj
    have hb : C+D*(θ r).val=κ*d (θ r) := by
      change κ*(width+e*T.val)+(-κ*e)*(θ r).val=κ*(width+e*(T.val-(θ r).val))
      ring
    have hβ : |C+D*(θ r).val|≤d (θ r)*k := by
      have hdr : 0<d (θ r) := hd (timeReverse T (θ r))
      rw [hb,abs_mul,abs_of_pos hdr,mul_comm (d (θ r)) k]
      exact mul_le_mul_of_nonneg_right hκ (hd (timeReverse T (θ r))).le
    have H := moving_mother_two_tilt_slice hj (d (θ r)) (C+D*(θ r).val)
      (-(A₁+B*(θ r).val)) (-(A₂-B*(θ r).val)) k (hd (timeReverse T (θ r))) hk hβ
    change N r^2≤_
    dsimp only [G₁,G₂,X₁,X₂,Z₁,Z₂]
    rw [(reverse_affine_tilt_factor W A₁ B C D r).1,
      (reverse_affine_tilt_factor W A₁ B C D r).2,
      (reverse_affine_tilt_factor W A₂ (-B) (-C) (-D) r).1,
      (reverse_affine_tilt_factor W A₂ (-B) (-C) (-D) r).2]
    simpa only [neg_neg,neg_mul,← neg_add,sub_eq_add_neg,ReverseClampedEvolution.toCurvaturePath,N] using H
  have iN : Integrable (fun r => N r^2) (timeMeasure T) :=
    ((ig₁.add ig₂).const_mul 78).mono' (hm.pow 2) (row.mono fun r hr => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (N r)),Pi.add_apply] using hr)
  have HI := integral_mono_ae iN ((ig₁.add ig₂).const_mul 78) row
  simp only [integral_const_mul,Pi.add_apply] at HI
  rw [integral_add ig₁ ig₂] at HI
  have H₁ := reverse_physical_tilt_reserved W hs hd o₁ u κ k hk hκ hU T.val ⟨T.property,le_rfl⟩
  have H₂ := reverse_physical_tilt_reserved W hs hd o₂ u (-κ) k hk (by simpa only [abs_neg] using hκ) hU T.val ⟨T.property,le_rfl⟩
  change ‖X₁ T.val‖^2+(∫ r in 0..T.val,G₁ r)≤_ at H₁
  have H₂' : ‖X₂ T.val‖^2+(∫ r in 0..T.val,G₂ r)≤
      ‖Real.exp A₂ • cellExp (-C) f‖^2*Real.exp (129*k^4*T.val) := by
    change ‖reverseAffineTiltState W A₂ (-B) (-C) (-D) T.val‖^2+
      (∫ r in 0..T.val,(affineWall T width e (timeReverse T (θ r)))⁻¹^4*
        ‖reverseAffineTiltCurvature W A₂ (-B) (-C) (-D) r‖^2+
          k^4*‖reverseAffineTiltState W A₂ (-B) (-C) (-D) r‖^2)≤_
    simpa only [A₂,B,C,D,θ,neg_mul,neg_neg] using H₂
  rw [intervalIntegral.integral_of_le T.property] at H₁ H₂'
  change ‖X₁ T.val‖^2+(∫ r,G₁ r ∂timeMeasure T)≤_ at H₁
  change ‖X₂ T.val‖^2+(∫ r,G₂ r ∂timeMeasure T)≤_ at H₂'
  change (‖X₁ T.val‖^2+‖X₂ T.val‖^2)+_≤_
  nlinarith only [HI,H₁,H₂']

/-- Physical chronological jet of the same reverse trajectory. The weights
are evaluated at the reflected age, so their space-time exponent remains
the original physical observer tilt. -/
theorem reverse_moving_mother_physical_with_endpoint (hs : 0<s)
    (hd : ∀ t,0<affineWall T width e t) (o₁ o₂ u κ k : ℝ)
    (hk : 1≤k) (hκ : |κ|≤k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (s+t.val)
      (affineWall T left v t+affineWall T width e t*y.val)-u|≤k^3) :
    let A₁ := κ*(left-o₁+(v-u)*T.val)
    let A₂ := -κ*(left-o₂+(v-u)*T.val)
    let B := -κ*(v-u)
    let C := κ*(width+e*T.val)
    let D := -κ*e
    let θ : ℝ → TimeInterval T := projIcc 0 T.val T.property
    let Z := timeReflection T.val (timeExtend W.ageCurvature)
    let N := fun r =>
      let a := timeReverse T (θ r)
      motherJetNorm
        (normalizedAffineTilt (C+D*a.val) (-(A₁+B*a.val)))
        (normalizedAffineTilt (-(C+D*a.val)) (-(A₂-B*a.val)))
        (affineWall T width e (θ r)) k (W.physicalPath (θ r))
        (cellVolterra (Z r)) (Z r)
    (‖reverseAffineTiltState W A₁ B C D T.val‖^2+‖reverseAffineTiltState W A₂ (-B) (-C) (-D) T.val‖^2)+
      (∫ r,N r^2 ∂timeMeasure T)/78≤
      (‖Real.exp A₁ • cellExp C f‖^2+‖Real.exp A₂ • cellExp (-C) f‖^2)*
        Real.exp (129*k^4*T.val) := by
  intro A₁ A₂ B C D θ Z N
  let Na := fun r => motherJetNorm
    (normalizedAffineTilt (C+D*(θ r).val) (-(A₁+B*(θ r).val)))
    (normalizedAffineTilt (-(C+D*(θ r).val)) (-(A₂-B*(θ r).val)))
    (affineWall T width e (timeReverse T (θ r))) k
    (W.agePath (θ r)) (cellVolterra (W.ageCurvature r)) (W.ageCurvature r)
  have he : ∀ᵐ r ∂timeMeasure T,N r^2=Na (T.val-r)^2 := by
    have ht := time_slab_reflect_ae (time_extend_restrict W.ageCurvature)
    have hz := ae_restrict_of_ae (μ := volume) (s := Ioc (0:ℝ) T.val)
      (time_reflection_ae T.val (timeExtend W.ageCurvature))
    filter_upwards [ht,hz,ae_restrict_mem (μ := volume)
      (measurableSet_Ioc (a := (0:ℝ)) (b := T.val))] with r htr hzr hr
    have hi := mem_Icc_of_Ioc hr
    have hp := physical_reverse_age_slice W r hi
    have hclock := reverse_clip_clock r hi
    change θ (T.val-r)=timeReverse T (θ r) at hclock
    change W.physicalPath (θ r)=W.agePath (θ (T.val-r)) at hp
    change Z r=timeExtend W.ageCurvature (T.val-r) at hzr
    rw [htr] at hzr
    dsimp only [N,Na]
    rw [hzr,hp,hclock,reverse_clock_involution]
  have hInt : (∫ r,N r^2 ∂timeMeasure T)=(∫ r,Na r^2 ∂timeMeasure T) := by
    rw [integral_congr_ae he]
    change (∫ r in Ioc (0:ℝ) T.val,Na (T.val-r)^2)=∫ r in Ioc (0:ℝ) T.val,Na r^2
    rw [← intervalIntegral.integral_of_le T.property,← intervalIntegral.integral_of_le T.property]
    simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left
      (f := fun r => Na r^2) (a := (0:ℝ)) (b := T.val) T.val
  rw [hInt]
  exact reverse_moving_mother_age_with_endpoint W hs hd o₁ o₂ u κ k hk hκ hU

end KS.Stability