import KS.Stability.Flanks.AmplitudeGate
open Set MeasureTheory Filter
open scoped NNReal Topology
namespace KS.Stability

/-- Integrate only the large-jump part of the actual energy balance on
one window. Arbitrarily many crossings of the half-jump threshold cost
a single space-time integral of the residual energy. -/
theorem macro_flank_weighted_transition_dissipation {a b a₀ κ : ℝ} (ab : a≤b) (ap : 0<a₀)
    (A E C err H : ℝ→ℝ) (K : ℝ≥0) (lip : LipschitzOnWith K A (Icc a b))
    (ac : AbsolutelyContinuousOnInterval E a b) (ep : ∀ t∈Icc a b,0≤E t)
    (cp : IntervalIntegrable C volume a b) (ei : IntervalIntegrable err volume a b)
    (en : ∀ᵐ t ∂volume.restrict (Ioc a b),0≤err t)
    (hi : IntervalIntegrable H volume a b) (hn : ∀ t∈Icc a b,0≤H t)
    (dom : ∀ t∈Icc a b,a₀/2<A t → A t<a₀ → E t≤H t)
    (pay : ∀ᵐ t ∂volume.restrict (Ioc a b),a₀/2<A t → macroFlankAmplitudeGate a₀ (A t)*(deriv E t+κ*C t)≤err t) :
    let gate:=fun t=>macroFlankAmplitudeGate a₀ (A t)
    κ*(∫ t in a..b,gate t*C t)≤E a+(∫ t in a..b,err t)+(2/a₀)*(K:ℝ)*(∫ t in a..b,H t) := by
  intro gate
  obtain ⟨bounds,low,high,L⟩:=macro_flank_amplitude_gate ap A K lip
  let c:=(2/a₀)*(K:ℝ)
  let F:=fun t=>gate t*E t
  have LI : LipschitzOnWith ⟨c,by dsimp only [c];positivity⟩ gate (uIcc a b):=by rwa [uIcc_of_le ab]
  have ag:=LI.absolutelyContinuousOnInterval
  have af : AbsolutelyContinuousOnInterval F a b:=ag.fun_mul ac
  have gi : IntervalIntegrable (fun t=>gate t*C t) volume a b:=cp.continuousOn_mul ag.continuousOn
  have le : ∀ᵐ t ∂volume.restrict (Ioc a b),deriv F t+κ*(gate t*C t)≤err t+c*H t:=by
    filter_upwards [pay,en,ae_restrict_of_ae ag.ae_differentiableAt,ae_restrict_of_ae ac.ae_differentiableAt,
      ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) b)] with t h nn dg de ht nend
    have hc:=Ioc_subset_Icc_self ht
    have hu : t∈uIcc a b:=by rwa [uIcc_of_le ab]
    have df : deriv F t=deriv gate t*E t+gate t*deriv E t:=((dg hu).hasDerivAt.mul (de hu).hasDerivAt).deriv
    have db : |deriv gate t|≤c:=norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 nend)) L
    have dbp:=mul_le_mul_of_nonneg_right ((le_abs_self _).trans db) (ep t hc)
    have c0 : 0≤c:=by dsimp only [c];positivity
    have charge : deriv gate t*E t≤c*H t:=by
      by_cases large : a₀≤A t
      · have maxed : IsLocalMax gate t:=Eventually.of_forall (fun u=>(bounds u).2.trans_eq (high t large).symm)
        rw [maxed.deriv_eq_zero,zero_mul];exact mul_nonneg c0 (hn t hc)
      by_cases small : A t≤a₀/2
      · have mined : IsLocalMin gate t:=Eventually.of_forall (fun u=>(low t small).trans_le (bounds u).1)
        rw [mined.deriv_eq_zero,zero_mul];exact mul_nonneg c0 (hn t hc)
      exact dbp.trans (mul_le_mul_of_nonneg_left (dom t hc (lt_of_not_ge small) (lt_of_not_ge large)) c0)
    have main : gate t*(deriv E t+κ*C t)≤err t:=by
      by_cases active : a₀/2<A t
      · exact h active
      · rw [show gate t=0 from low t (le_of_not_gt active),zero_mul];exact nn
    rw [df];linarith only [charge,main]
  have balance : (∫ t in a..b,deriv F t+κ*(gate t*C t))≤∫ t in a..b,err t+c*H t:=by
    rw [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
    exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp (af.intervalIntegrable_deriv.add (gi.const_mul κ)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp (ei.add (hi.const_mul c))) le
  rw [intervalIntegral.integral_add af.intervalIntegrable_deriv (gi.const_mul κ),af.integral_deriv_eq_sub,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add ei (hi.const_mul c),intervalIntegral.integral_const_mul] at balance
  have first : F a≤E a:=mul_le_of_le_one_left (ep a ⟨le_rfl,ab⟩) (bounds a).2
  have last : 0≤F b:=mul_nonneg (bounds b).1 (ep b ⟨ab,le_rfl⟩)
  linarith only [balance,first,last]

theorem macro_flank_gated_transition_dissipation {a b a₀ κ : ℝ} (ab : a≤b) (ap : 0<a₀)
    (A E C err H : ℝ→ℝ) (K : ℝ≥0) (lip : LipschitzOnWith K A (Icc a b))
    (ac : AbsolutelyContinuousOnInterval E a b) (ep : ∀ t∈Icc a b,0≤E t)
    (cp : IntervalIntegrable C volume a b) (ei : IntervalIntegrable err volume a b)
    (en : ∀ᵐ t ∂volume.restrict (Ioc a b),0≤err t)
    (hi : IntervalIntegrable H volume a b) (hn : ∀ t∈Icc a b,0≤H t)
    (dom : ∀ t∈Icc a b,a₀/2<A t → A t<a₀ → E t≤H t)
    (pay : ∀ᵐ t ∂volume.restrict (Ioc a b),a₀/2<A t → deriv E t+κ*C t≤err t) :
    let gate:=fun t=>macroFlankAmplitudeGate a₀ (A t)
    κ*(∫ t in a..b,gate t*C t)≤E a+(∫ t in a..b,err t)+(2/a₀)*(K:ℝ)*(∫ t in a..b,H t) := by
  apply macro_flank_weighted_transition_dissipation ab ap A E C err H K lip ac ep cp ei en hi hn dom
  have B:=(macro_flank_amplitude_gate ap A K lip).1
  filter_upwards [pay,en] with t ht he
  intro active
  exact (mul_le_mul_of_nonneg_left (ht active) (B t).1).trans (mul_le_of_le_one_left he (B t).2)


theorem macro_flank_gated_dissipation {a b a₀ κ : ℝ} (ab : a≤b) (ap : 0<a₀)
    (A E C err : ℝ→ℝ) (K : ℝ≥0) (lip : LipschitzOnWith K A (Icc a b))
    (ac : AbsolutelyContinuousOnInterval E a b) (ep : ∀ t∈Icc a b,0≤E t)
    (cp : IntervalIntegrable C volume a b) (ei : IntervalIntegrable err volume a b)
    (en : ∀ᵐ t ∂volume.restrict (Ioc a b),0≤err t)
    (pay : ∀ᵐ t ∂volume.restrict (Ioc a b),a₀/2<A t → deriv E t+κ*C t≤err t) :
    let gate:=fun t=>macroFlankAmplitudeGate a₀ (A t)
    κ*(∫ t in a..b,gate t*C t)≤E a+(∫ t in a..b,err t)+(2/a₀)*(K:ℝ)*(∫ t in a..b,E t) := by
  exact macro_flank_gated_transition_dissipation ab ap A E C err E K lip ac ep cp ei en
    ac.continuousOn.intervalIntegrable ep (fun _ _ _ _=>le_rfl) pay
end KS.Stability
