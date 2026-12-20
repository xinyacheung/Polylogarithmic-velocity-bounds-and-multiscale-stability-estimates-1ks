import KS.Stability.Localization.DissipationCore
open Set MeasureTheory
namespace KS.Stability
/-- Fixed physical centers tile the enlarged radius nB. The same centers
are used at all times, so their suprema are taken only after integration. -/
theorem local_fixed_cover {B c : ℝ} (n : ℕ) (f : ℝ→ℝ) (cf : Continuous f) :
    let center := fun i : ℕ => c-(n:ℝ)*B+(2*i+1)*B
    (∫ x in c-(n:ℝ)*B..c+(n:ℝ)*B,f x)=∑ i∈Finset.range n,∫ x in center i-B..center i+B,f x := by
  intro center
  let z := fun i : ℕ => c-(n:ℝ)*B+2*(i:ℝ)*B
  have E := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (f:=f) (a:=z) (n:=n)
    (fun i _ => cf.intervalIntegrable _ _)
  have first : z 0=c-(n:ℝ)*B := by dsimp [z]; ring
  have last : z n=c+(n:ℝ)*B := by dsimp [z]; ring
  rw [←first,←last,←E]
  apply Finset.sum_congr rfl
  intro i _
  rw [show z i=center i-B by dsimp [z,center]; ring,show z (i+1)=center i+B by dsimp [z,center]; push_cast; ring]
theorem local_fixed_cover_spacetime {B c a b M : ℝ} (bp : 0<B) (ab : a≤b) (n : ℕ) (f : ℝ→ℝ→ℝ)
    (slice : ∀ t∈Icc a b,Continuous (f t))
    (joint : ∀ l h : ℝ,ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc l h)) :
    let center := fun i : ℕ => c-(n:ℝ)*B+(2*i+1)*B
    (∀ i<n,(∫ t in a..b,∫ x in center i-B..center i+B,f t x)≤M) →
    (∫ t in a..b,∫ x in c-(n:ℝ)*B..c+(n:ℝ)*B,f t x)≤(n:ℝ)*M := by
  intro center bounds
  let H := fun i t => ∫ x in center i-B..center i+B,f t x
  have integrable (i : ℕ) : IntervalIntegrable (H i) volume a b :=
    local_box_time_integrable ab (by linarith only [bp] : center i-B≤center i+B) f (joint _ _)
  have E : (∫ t in a..b,∫ x in c-(n:ℝ)*B..c+(n:ℝ)*B,f t x)=∫ t in a..b,∑ i∈Finset.range n,H i t := by
    apply intervalIntegral.integral_congr; rw [uIcc_of_le ab]; intro t ht
    exact local_fixed_cover n (f t) (slice t ht)
  rw [E,intervalIntegral.integral_finsetSum (fun i _ => integrable i)]
  exact (Finset.sum_le_sum (fun i hi => bounds i (Finset.mem_range.mp hi))).trans_eq (by simp)
end KS.Stability