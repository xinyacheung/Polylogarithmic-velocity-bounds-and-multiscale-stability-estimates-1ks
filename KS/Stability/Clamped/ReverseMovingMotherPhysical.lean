import KS.Stability.Clamped.ReverseMovingMotherAge
import KS.Stability.Estimates.ChronologicalReverseJet
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}

theorem reverse_clip_clock (r : ℝ) (hr : r∈Icc 0 T.val) :
    (projIcc 0 T.val T.property (T.val-r) : TimeInterval T)=
      timeReverse T (projIcc 0 T.val T.property r) := by
  apply Subtype.ext
  have h₁ := congrArg Subtype.val (projIcc_of_mem T.property hr)
  have h₂ := congrArg Subtype.val (projIcc_of_mem T.property
    (show T.val-r∈Icc (0:ℝ) T.val from ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩))
  change (projIcc 0 T.val T.property (T.val-r)).val=T.val-(projIcc 0 T.val T.property r).val
  rw [h₁,h₂]

theorem reverse_clock_involution (t : TimeInterval T) :
    timeReverse T (timeReverse T t)=t := by
  apply Subtype.ext
  change T.val-(T.val-t.val)=t.val
  ring

variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left width v e M : ℝ} {f : CellL2}
  (W : ReverseClampedEvolution φ hφ s (affineWall T left v)
    (affineWall T width e) v e M f)

/-- Physical chronological jet of the same reverse trajectory. The weights
are evaluated at the reflected age, so their space-time exponent remains
the original physical observer tilt. -/
theorem reverse_moving_mother_physical (hs : 0<s)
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
    (∫ r,N r^2 ∂timeMeasure T)≤
      78*(‖Real.exp A₁ • cellExp C f‖^2+‖Real.exp A₂ • cellExp (-C) f‖^2)*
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
  exact reverse_moving_mother_age W hs hd o₁ o₂ u κ k hk hκ hU

end KS.Stability
