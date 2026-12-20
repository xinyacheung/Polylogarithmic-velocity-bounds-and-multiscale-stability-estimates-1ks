import KS.Stability.DeepWings.FiniteEnvelopeTransport
import KS.Stability.PhysicalSpace.ActualPhysicalSpatialJetsMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- On one true buffered wing, a signed centered velocity moment is
controlled by the envelope-slope variation and the height deficit.
No pointwise smallness of the unsmoothed velocity is used. -/
theorem PhysicalFiniteHeightLayer.wing_centered_moment {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {t c d m S D K : ℝ} (ap : 0<j.a)
    (ht : t∈Ioo j.a j.b) (cd : c≤d) (_Sp : 0≤S) (_Dp : 0≤D)
    (room : Icc c d⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (lip : ∀ x∈Ioo j.u j.v,∀ y∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t x-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t y|≤K*|x-y|)
    (ζ : ℝ → ℝ) (Z : ContDiff ℝ 1 ζ) (zc : ζ c=0) (zd : ζ d=0) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch t
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch t
    let C := twoFootEnvelopeIn H j.age j.u j.v
    let Δ := fun x => H x-C x
    let p := deriv C
    (∀ x∈Icc c d,ζ x≠0 → |p x-m|≤S) →
    (∀ x∈Icc c d,deriv ζ x≠0 → Δ x≤D) →
    |∫ x in c..d,ζ x*(U x-m)|≤S*(∫ x in c..d,|ζ x|)+D*(∫ x in c..d,|deriv ζ x|) := by
  intro H U C Δ p small height
  let J := Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ))
  have in0 (x : ℝ) (hx : x∈Ioo j.u j.v) := hasDerivAt_physicalKSGalileanHeight_space φ hφ
    j.speed j.epoch t x (ap.trans ht.1)
  have st := j.spaceLip t (Ioo_subset_Icc_self ht)
  let κ : ℝ≥0 := ⟨max K j.age⁻¹,(inv_pos.mpr j.hAge).le.trans (le_max_right ..)⟩
  have pL : LipschitzOnWith κ p J := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    change |p x-p y|≤max K j.age⁻¹*|x-y|
    exact (finiteTwoFoot_local_slope_lipschitz j.huv j.hAge j.L.coe_nonneg st in0 lip).2 x hx y hy
  have pc := (pL.mono room).continuousOn
  have uc : Continuous U := ((physicalKSHeightSlope_space_contDiff_four φ hφ (ap.trans ht.1)).continuous.comp
    (continuous_id.add continuous_const)).sub continuous_const
  have Δd (x : ℝ) (hx : x∈Icc c d) := finiteTwoFoot_wing_transport j.huv j.hAge j.L.coe_nonneg st in0 lip x (room hx)
  have Δc : ContinuousOn Δ (Icc c d) := fun x hx => ((Δd x hx).2.1.continuousAt).continuousWithinAt
  have Fint : IntervalIntegrable (fun x => (U x-p x)*ζ x) volume c d :=
    ((uc.continuousOn.sub pc).mul Z.continuous.continuousOn).intervalIntegrable_of_Icc cd
  have Gint : IntervalIntegrable (fun x => Δ x*deriv ζ x) volume c d :=
    (Δc.mul (Z.continuous_deriv (by norm_num)).continuousOn).intervalIntegrable_of_Icc cd
  have Dint : IntervalIntegrable (fun x => U x-p x) volume c d :=
    (uc.continuousOn.sub pc).intervalIntegrable_of_Icc cd
  have I := intervalIntegral.integral_deriv_mul_eq_sub
    (u:=Δ) (v:=ζ) (fun x hx => (Δd x (by simpa only [uIcc_of_le cd] using hx)).2.1)
    (fun x _ => (Z.differentiable (by norm_num) x).hasDerivAt) Dint
    ((Z.continuous_deriv (by norm_num)).intervalIntegrable c d)
  rw [zc,zd,mul_zero,mul_zero,sub_self] at I
  let Q := fun x => ζ x*(p x-m)
  let B := fun x => Δ x*deriv ζ x
  have qi : IntervalIntegrable Q volume c d :=
    (Z.continuous.continuousOn.mul (pc.sub continuousOn_const)).intervalIntegrable_of_Icc cd
  have lhs : (∫ x in c..d,ζ x*(U x-m))=(∫ x in c..d,Q x)-(∫ x in c..d,B x) := by
    have H := intervalIntegral.integral_add qi Fint
    have eq (x : ℝ) : ζ x*(U x-m)=Q x+(U x-p x)*ζ x := by dsimp only [Q]; ring
    simp_rw [eq]
    rw [H]
    change (∫ x in c..d,(U x-p x)*ζ x+Δ x*deriv ζ x)=0 at I
    rw [intervalIntegral.integral_add Fint Gint] at I
    dsimp only [B]
    linarith only [I]
  rw [lhs]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (intervalIntegral.abs_integral_le_integral_abs cd).trans ?_
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (μ:=volume) cd qi.abs ((Z.continuous.abs.intervalIntegrable c d).const_mul S)
    intro x hx
    by_cases hz : ζ x=0
    · simp [Q,hz]
    · dsimp only [Q]
      rw [abs_mul,mul_comm S]
      exact mul_le_mul_of_nonneg_left (small x hx hz) (abs_nonneg _)
  · refine (intervalIntegral.abs_integral_le_integral_abs cd).trans ?_
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (μ:=volume) cd Gint.abs
      (((Z.continuous_deriv (by norm_num)).abs.intervalIntegrable c d).const_mul D)
    intro x hx
    change |Δ x*deriv ζ x|≤D*|deriv ζ x|
    by_cases hz : deriv ζ x=0
    · simp [hz]
    · rw [abs_mul,abs_of_nonneg ((Δd x hx).1)]
      exact mul_le_mul_of_nonneg_right (height x hx hz) (abs_nonneg _)

end KS.Stability
