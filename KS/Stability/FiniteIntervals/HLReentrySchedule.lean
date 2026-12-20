import KS.Stability.FiniteIntervals.HLReentryEventualBudget
import KS.Stability.FiniteIntervals.HLReentryPhysicalBudgets
import KS.Stability.FiniteIntervals.HLReentryFirstStop
open Set Filter Finset
namespace KS.Stability
/-- Fixed physical re-entry schedule for each sufficiently large V. At the
first stopping index the old-scale ball is at least one, prior scales meet
the radius and fee thresholds, and half the broad physical tube survives. -/
theorem finite_HL_reentry_schedule {κ j F K C J d l η : ℝ} (hk : 0<κ)
    (hk₁ : κ≤1) (hj : (211/200:ℝ)*κ<j) (F1 : 1≤F) (K1 : 1≤K)
    (C1 : 1≤C) (J1 : 1≤J) (dp : 0<d) (dsmall : d≤1/2) (lp : 0<l)
    (lpaid : l≤d^5) (lq : l≤1/4) (rate : d^21≤l^4) (ep : 0<η) (grow : 1≤d*l*F) :
    ∀ᶠ V : ℝ in atTop,
      let r := V^(-(1/3:ℝ))
      let h := r^4*V^j
      let M := (r^3)⁻¹
      let σ := V^(-κ)
      let L := V^(κ/20)
      let k := K*L^(1/6:ℝ)
      let B := k*L/2
      let kN := fun i : ℕ => d^i*k
      let BN := fun i : ℕ => (d*l)^i*B
      let rN := fun i : ℕ => r/(kN i)
      let A := fun i : ℕ => J*(1+(kN i)⁻¹^5)
      let T := fun i : ℕ => (BN i)^(3/2:ℝ)
      let W := fun i : ℕ => C*BN i*(1+Real.log (2+A i+BN i))
      ∃ n : ℕ, (∀ i<n,F≤BN i ∧ (rN i)^2*(BN i)^(3/4:ℝ)≤η) ∧
        (∑ i∈range n,(rN i)^4*T i)≤h*σ/16 ∧ (∑ i∈range n,rN i*W i)≤h*M*σ/16 ∧
        1≤BN n/kN n ∧ (kN n)^25≤16*F^4*K^21*L^(-(1/2:ℝ)) := by
  let P := 21+Real.log (2+2*J+K)+Real.log (d⁻¹^5)
  have D1 : 1≤d⁻¹^5 := one_le_pow₀ ((one_le_inv₀ dp).mpr (by linarith))
  have Ppos : 0<P := by
    have l₁ := Real.log_nonneg (by linarith only [J1,K1] : 1≤2+2*J+K)
    have l₂ := Real.log_nonneg D1
    dsimp only [P]; linarith only [l₁,l₂]
  have threshold := finite_HL_reentry_eventual_budget hk hk₁ hj F1 K1 (zero_lt_one.trans_le C1) Ppos ep
  filter_upwards [threshold] with V paid
  intro r h M σ L k B kN BN rN A T W
  obtain ⟨hV,large,age,side,fee,finalPay⟩ := paid
  have vp := zero_lt_one.trans_le hV
  have rp : 0<r := Real.rpow_pos_of_pos vp _
  have L1 : 1≤L := Real.one_le_rpow hV (by positivity)
  have kp : 0<k := mul_pos (zero_lt_one.trans_le K1) (Real.rpow_pos_of_pos (zero_lt_one.trans_le L1) _)
  have bp : 0<B := by dsimp only [B]; positivity
  have s1 : d*l<1 := by nlinarith only [mul_le_mul dsmall lq lp.le (by norm_num : (0:ℝ)≤1/2)]
  obtain ⟨n,_,lo,hi,early⟩ := finite_HL_reentry_first_stop (mul_pos dp lp) s1 (zero_lt_one.trans_le F1) large
  obtain ⟨times,sides,fees⟩ := finite_HL_reentry_physical_budgets rp dp dsmall lp lpaid lq K1 L1 C1 J1
  have kpower := finite_HL_reentry_stopping_rate K1 L1 dp lp rate n hi.le
  have knp : 0<kN n := mul_pos (pow_pos dp _) kp
  have kn1 : kN n≤1 := by
    by_contra! contra
    have strict := one_lt_pow₀ contra (by decide : (25:ℕ)≠0)
    exact (not_lt_of_ge (kpower.trans finalPay)) strict
  refine ⟨n,fun i hi => ⟨early i hi,(fees i).trans fee⟩,(times n).trans age,(sides n).trans side,?_,kpower⟩
  apply (le_div_iff₀ knp).mpr
  simpa only [one_mul] using kn1.trans (grow.trans lo)
end KS.Stability
