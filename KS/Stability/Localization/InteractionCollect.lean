import KS.Stability.Localization.InteractionDual
open Set MeasureTheory
namespace KS.Stability
/-- Fixed-band representatives are paid using time-independent dual charges.
The only time integrands are actual signed interval currents at those fixed
representatives and the local price of their weighted combination. -/
theorem local_interaction_collect {ι : Type*} (s : Finset ι) {a b C : ℝ} (ab : a≤b) (cp : 0≤C)
    (Q E₀ E₁ : ι→ℝ) (R : ι→ℝ→ℝ) (P : ℝ→ℝ) (qp : ∀ i∈s,0≤Q i)
    (ip : IntervalIntegrable P volume a b) (pp : ∀ t∈Icc a b,0≤P t)
    (ir : ∀ i∈s,IntervalIntegrable (R i) volume a b)
    (balance : ∀ i∈s,Q i/12=E₁ i-E₀ i-(∫ t in a..b,R i t))
    (endpoints : ∀ c : ι→ℝ,(∀ i∈s,0≤c i) →
      (∑ i∈s,c i*(E₁ i-E₀ i))≤C*Real.sqrt (∑ i∈s,(c i)^2))
    (bulk : ∀ t∈Icc a b,∀ c : ι→ℝ,(∀ i∈s,0≤c i) →
      -(∑ i∈s,c i*R i t)≤Real.sqrt (∑ i∈s,(c i)^2)*P t) :
    (∑ i∈s,(Q i)^2)≤(12*(C+∫ t in a..b,P t))^2 := by
  have pos := intervalIntegral.integral_nonneg (μ:=volume) ab pp
  apply local_interaction_weight_recover s Q (by positivity) qp
  intro c hc
  let N := Real.sqrt (∑ i∈s,(c i)^2)
  have ni : 0≤N := Real.sqrt_nonneg _
  have is (i : ι) (hi : i∈s) : IntervalIntegrable (fun t => c i*R i t) volume a b := (ir i hi).const_mul _
  have integ : IntervalIntegrable (fun t => ∑ i∈s,c i*R i t) volume a b := by
    have e : (fun t => ∑ i∈s,c i*R i t)=(∑ i∈s,fun t => c i*R i t) := by
      funext t; simp only [Finset.sum_apply]
    rw [e]; exact IntervalIntegrable.sum s is
  have paid := intervalIntegral.integral_mono_on (μ:=volume) ab integ.neg (ip.const_mul N) (fun t ht => bulk t ht c hc)
  change (∫ t in a..b,-(∑ i∈s,c i*R i t))≤(∫ t in a..b,N*P t) at paid
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum is] at paid
  simp only [intervalIntegral.integral_const_mul] at paid
  have eq : (∑ i∈s,c i*Q i)/12=(∑ i∈s,c i*(E₁ i-E₀ i))-(∑ i∈s,c i*(∫ t in a..b,R i t)) := by
    rw [Finset.sum_div,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have B := congrArg (fun z : ℝ => c i*z) (balance i hi)
    linarith only [B]
  change _≤N*(12*(C+∫ t in a..b,P t))
  nlinarith only [eq,paid,endpoints c hc]
end KS.Stability