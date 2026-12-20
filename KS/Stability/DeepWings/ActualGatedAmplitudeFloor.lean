import KS.Stability.DeepWings.ActualFrozenPhaseMeasuredJet
import KS.Stability.Flanks.GatedDissipation

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- A positive global template amplitude whose derivative on the
physical gate is the derivative of the originally measured jump.
The floor plays no role in the active phase balance. -/
theorem actual_deep_wing_gate_amplitude_floor {a b a₀ V : ℝ} (ap : 0<a₀) (av : a₀≤V)
    (A : ℝ→ℝ) (K : ℝ≥0) (Al : LipschitzOnWith K A (Icc a b))
    (cap : ∀ t∈Icc a b,A t≤V) :
    let aRef := fun t=>max (a₀/4) (A t)
    let k := fun t=>(aRef t)^(1/3:ℝ)
    LipschitzOnWith K aRef (Icc a b) ∧
    (∀ t,0<aRef t ∧ 0<k t ∧ (k t)^3=aRef t) ∧
    (∀ t∈Icc a b,(k t)^3≤V) ∧
    (∀ t∈Ioo a b,a₀/2<A t →
      aRef =ᶠ[𝓝 t] A) := by
  intro aRef k
  have ep : 0<a₀/4 := by positivity
  have aP (t : ℝ) : 0<aRef t := ep.trans_le (le_max_left ..)
  have kP (t : ℝ) : 0<k t := Real.rpow_pos_of_pos (aP t) _
  have K₃ (t : ℝ) : (k t)^3=aRef t := by
    dsimp only [k]
    rw [←Real.rpow_natCast,←Real.rpow_mul (aP t).le]
    norm_num
  refine ⟨?_,fun t=>⟨aP t,kP t,K₃ t⟩,?_,?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    have H := Al.dist_le_mul t ht s hs
    simp only [Real.dist_eq] at H ⊢
    let B := (K:ℝ)*|t-s|
    change |A t-A s|≤B at H
    change |aRef t-aRef s|≤B
    have Bp : 0≤B := mul_nonneg K.coe_nonneg (abs_nonneg _)
    have h₁ : aRef t≤aRef s+B := by
      apply max_le
      · exact (le_max_left ..).trans (le_add_of_nonneg_right Bp)
      · have d : A t-A s≤B := (le_abs_self _).trans H
        have u : A s≤aRef s := le_max_right ..
        linarith only [d,u]
    have h₂ : aRef s≤aRef t+B := by
      apply max_le
      · exact (le_max_left ..).trans (le_add_of_nonneg_right Bp)
      · have d : A s-A t≤B := by linarith only [(abs_le.mp H).1]
        have h : A t≤aRef t := le_max_right ..
        linarith only [d,h]
    exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  · intro t ht
    rw [K₃ t]
    exact max_le (by linarith only [av,ap]) (cap t ht)
  · intro t ht active
    have ac : ContinuousAt A t := Al.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have near : ∀ᶠ s in 𝓝 t,a₀/4<A s := ac.preimage_mem_nhds
      (Ioi_mem_nhds (show a₀/4<A t by linarith only [active,ap]))
    exact near.mono (fun _ hs=>max_eq_right hs.le)

/-- Use the same frozen phase and same measured derivative whenever
the amplitude gate is active. -/
theorem actual_deep_wing_gate_frozen_phase_time_jet
    {a b a₀ V t m₁ A₁ ξ x : ℝ} (ap : 0<a₀) (av : a₀≤V)
    (A m Φ : ℝ→ℝ) (K : ℝ≥0) (Al : LipschitzOnWith K A (Icc a b))
    (cap : ∀ τ∈Icc a b,A τ≤V) (ht : t∈Ioo a b) (active : a₀/2<A t)
    (dm : HasDerivAt m m₁ t) (da : HasDerivAt A A₁ t) (cf : Differentiable ℝ Φ) :
    let aRef := fun τ=>max (a₀/4) (A τ)
    let k := fun τ=>(aRef τ)^(1/3:ℝ)
    let y := k t*(x-ξ)
    HasDerivAt (fun τ=>m τ+(k τ)^3*Φ (k τ*(x-ξ))) (m₁+A₁*(Φ y+y*deriv Φ y/3)) t := by
  intro aRef k y
  obtain ⟨_,pos,_,loc⟩:=actual_deep_wing_gate_amplitude_floor ap av A K Al cap
  have da' : HasDerivAt aRef A₁ t := da.congr_of_eventuallyEq (loc t ht active)
  have h := actual_deep_wing_frozen_phase_amplitude_time_jet Φ m aRef (ξ:=ξ) (x:=x) dm da' (pos t).1 (cf _)
  have this : ∀ τ,(k τ)^3=aRef τ := fun τ=>(pos τ).2.2
  exact h.congr_of_eventuallyEq (Eventually.of_forall (fun τ=>by
    change m τ+(k τ)^3*Φ (k τ*(x-ξ))=m τ+aRef τ*Φ (k τ*(x-ξ))
    rw [this τ]))



end KS.Stability
