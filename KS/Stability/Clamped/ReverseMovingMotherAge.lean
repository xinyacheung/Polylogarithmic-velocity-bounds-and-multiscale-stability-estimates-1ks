import KS.Stability.Clamped.ReversePhysicalTiltReserved
import KS.Stability.PhysicalSpace.TiltReturnSlice
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}

theorem reverse_compact_tilt_apply (A B C D : ℝ) (t : TimeInterval T) (p : CellL2) :
    cellMultiplication (compactTiltJet T A B C D 0 t) p =
      Real.exp (A+B*t.val) • cellExp (C+D*t.val) p := by
  let j := affineTimeTest A B C D t.val
  have hj : j 0=Real.exp (A+B*t.val) • cellExpC (C+D*t.val) := by
    ext y
    change Real.exp (A+B*t.val+(C+D*t.val)*y)=Real.exp (A+B*t.val)*Real.exp ((C+D*t.val)*y)
    rw [Real.exp_add]
  change cellMulC (j 0) p=_
  rw [hj,mulC_smul]
  rfl

theorem reverse_moving_mother_measurable
    (A₁ A₂ B C D k : ℝ) (d : C(TimeInterval T,ℝ))
    (p dp z : ℝ → CellL2) (hp : MemLp p 2 (timeMeasure T))
    (hdp : MemLp dp 2 (timeMeasure T)) (hz : MemLp z 2 (timeMeasure T)) :
    let θ : ℝ → TimeInterval T := projIcc 0 T.val T.property
    AEStronglyMeasurable (fun r => motherJetNorm
      (normalizedAffineTilt (C+D*(θ r).val) (-(A₁+B*(θ r).val)))
      (normalizedAffineTilt (-(C+D*(θ r).val)) (-(A₂-B*(θ r).val)))
      (d (θ r)) k (p r) (dp r) (z r)) (timeMeasure T) := by
  intro θ
  let q₁ := compactTiltJet T A₁ B C D 0
  let q₂ := compactTiltJet T A₂ (-B) (-C) (-D) 0
  have hh (f : ℝ → CellL2) (hf : MemLp f 2 (timeMeasure T)) :
      AEStronglyMeasurable (fun r => ‖cellMultiplication (q₁ (θ r)) (f r)‖+
        ‖cellMultiplication (q₂ (θ r)) (f r)‖) (timeMeasure T) :=
    (time_multiplier_memLp q₁ f hf).aestronglyMeasurable.norm.add
      (time_multiplier_memLp q₂ f hf).aestronglyMeasurable.norm
  have hd : AEStronglyMeasurable (fun r => d (θ r)) (timeMeasure T) :=
    (d.continuous.comp continuous_projIcc).aestronglyMeasurable
  have H := (((hh p hp).const_mul (k^2)).add ((hh dp hdp).div₀ hd)).add
    ((hh z hz).div₀ (hd.pow 2))
  convert H using 1
  funext r
  dsimp only [motherJetNorm,twoTiltNorm]
  simp only [normalized_affine_multiplier,neg_neg]
  dsimp only [q₁,q₂]
  simp only [reverse_compact_tilt_apply,neg_mul,← neg_add,sub_eq_add_neg,Pi.add_apply,Pi.div_apply,Pi.pow_apply]

variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left width v e M : ℝ} {f : CellL2}
  (W : ReverseClampedEvolution φ hφ s (affineWall T left v)
    (affineWall T width e) v e M f)

/-- Both tilts consume the actual full-age graph once each; their summed
terminal costs remain explicit. -/
theorem reverse_moving_mother_age (hs : 0<s)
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
    (∫ r,N r^2 ∂timeMeasure T)≤
      78*(‖Real.exp A₁ • cellExp C f‖^2+‖Real.exp A₂ • cellExp (-C) f‖^2)*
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
  nlinarith only [HI,H₁,H₂',sq_nonneg ‖X₁ T.val‖,sq_nonneg ‖X₂ T.val‖]

end KS.Stability
