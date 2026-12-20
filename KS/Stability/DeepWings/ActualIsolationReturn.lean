import KS.Stability.DeepWings.ActualEncounterClock
open Set Filter MeasureTheory
open scoped NNReal Topology
namespace KS.Stability

/-- Returning from the inner isolation threshold to twice that threshold
costs a positive time interval, even if the edge approaches it many times.
The estimate only integrates the clipped gap, so fast excursions outside
the isolation band do not enter the switch count. -/
theorem actual_deep_wing_isolation_return {a b L W ρ : ℝ} (ab : a≤b) (Lp : 0<L)
    (Wp : 0<W) (rp : 0≤ρ) (D : ℝ → ℝ) (K : ℝ≥0)
    (lip : LipschitzWith K D) (da : D a≤W) (db : 2*W≤D b)
    (base : ∀ᵐ τ ∂(volume.restrict (Ioc a b)),deriv D τ≤D τ/L+ρ) :
    W≤(b-a)*(2*W/L+ρ) := by
  let Z := fun t => min (D t) (2*W)
  let N := 2*W/L+ρ
  have Np : 0≤N := by dsimp only [N]; positivity
  have ac := (lip.min_const (2*W)).lipschitzOnWith.absolutelyContinuousOnInterval (a:=a) (b:=b)
  change AbsolutelyContinuousOnInterval Z a b at ac
  have zd : ∀ᵐ τ ∂(volume.restrict (Ioc a b)),deriv Z τ≤N := by
    filter_upwards [base] with τ base
    by_cases Q : D τ<2*W
    · have eq : Z=ᶠ[𝓝 τ] D := (lip.continuous.continuousAt.eventually_lt continuousAt_const Q).mono
          (fun s hs => min_eq_left hs.le)
      rw [eq.deriv_eq]
      exact base.trans (add_le_add (div_le_div_of_nonneg_right Q.le Lp.le) le_rfl)
    · have q : Z τ=2*W := min_eq_right (not_lt.mp Q)
      have hd : IsLocalMax Z τ := Eventually.of_forall (fun s => by rw [q]; exact min_le_right ..)
      rwa [hd.deriv_eq_zero]
  have pay : (∫ τ in a..b,deriv Z τ)≤∫ _ in a..b,N := by
    rw [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
    exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp ac.intervalIntegrable_deriv)
      (integrable_const N) zd
  rw [ac.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_eq_mul] at pay
  have za : Z a≤W := (min_le_left ..).trans da
  have zb : Z b=2*W := min_eq_right db
  linarith only [pay,za,zb]

end KS.Stability
