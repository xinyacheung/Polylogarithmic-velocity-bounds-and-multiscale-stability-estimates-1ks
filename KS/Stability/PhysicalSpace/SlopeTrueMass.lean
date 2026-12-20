import KS.Stability.PhysicalSpace.SlopeRectangleBudget
import KS.Stability.PhysicalSpace.SlopeFixedEndpoints

open MeasureTheory Set SchwartzMap Filter
open scoped NNReal ENNReal Topology
namespace KS.Stability

/-- The conservative receiver energy on a true positive elapsed band:
all derivatives of the velocity, mollifier widths and outer cutoffs
have disappeared from the estimate. -/
theorem slope_true_mass (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (f : realL2Space) (a b : TimeInterval T)
    (ha : 0 < a.val) (hab : a.val ≤ b.val) (m o k : ℝ) (hm : |m|=1) (hk : 1 ≤ k)
    (hcap : ∀ t ∈ Icc ((s:ℝ)+a.val) ((s:ℝ)+b.val), ∀ x, |physicalKSHeightSlope φ hφ t x| ≤ k^3) :
    let z := slopeU φ hφ s T f
    let τ := projIcc 0 T.val T.property
    let w := daviesWeight m o
    let E := fun v : ℝ => ∫ x,w x*((z (τ v) x).re)^2
    E b.val-E a.val ≤ 58*k^4*(∫ v in a.val..b.val,E v) := by
  intro z τ w E
  obtain ⟨L,hL,H⟩ := slope_rectangle_budget φ hφ s T hs f a b ha hab m o k hm hk hcap
  let ε := fun n : ℕ => ((n : ℝ)+1)⁻¹
  have hp (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε : Tendsto ε atTop (𝓝 0) := by simpa only [ε,one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let ρ := fun n => physicalLinearizedHeightMollifier (ε n) (hp n)
  let W := fun n (v : ℝ) => ∫ x,w x*(conservative_convolution (z (τ v)) (ρ n) x)^2
  have hw := (davies_weight_caps m o).1.continuous
  have hb (x : ℝ) : |w x| ≤ 1 := (abs_of_pos ((davies_weight_caps m o).2 x).1).trans_le ((davies_weight_caps m o).2 x).2.1
  have hwM : MemLp w ∞ volume := memLp_top_of_bound hw.aestronglyMeasurable 1 (.of_forall hb)
  have he (v : ℝ) : Tendsto (fun n => W n v) atTop (𝓝 (E v)) := slope_endpoint_limit z (τ v) w hwM
  let P := b.val-a.val
  let N := 29*k^4*(∫ v in a.val..b.val,E v)
  have HH (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) : (E b.val-E a.val)/2 ≤ N+P*L*η := by
    obtain ⟨δ,hδ,HS⟩ := H η hη hη₁
    have Hlhs := ((he b.val).sub (he a.val)).div_const 2
    have Hrhs : Tendsto (fun n => N+P*(L*(η+ε n))) atTop (𝓝 (N+P*L*η)) := by
      simpa only [add_zero,mul_assoc] using (((hε.const_add η).const_mul L).const_mul P).const_add N
    apply le_of_tendsto_of_tendsto Hlhs Hrhs
    filter_upwards [hε.eventually (gt_mem_nhds hδ)] with n hn
    obtain ⟨hc,hi,hpos,hmass,hsupp⟩ := physicalLinearizedHeightMollifier_spec (ε n) (hp n)
    obtain ⟨A,hA,hR⟩ := HS (ρ n) (ε n) (hp n) hn hc hpos hi hmass hsupp
    apply slope_fixed_rect_to_endpoints w hw hb (z (τ a.val)) (z (τ b.val)) (ρ n) hc
      (N+P*(L*(η+ε n))) P A
    intro R hr
    apply (hR R hr).trans_eq
    dsimp only [N,P]; ring
  have HH' : ∀ n : ℕ, (E b.val-E a.val)/2 ≤ N+P*L*(ε n) := fun n => HH _ (hp n) (by
    dsimp only [ε]; exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have ht : Tendsto (fun n => N+P*L*(ε n)) atTop (𝓝 N) := by simpa using (hε.const_mul (P*L)).const_add N
  have Hfinal := ge_of_tendsto ht (.of_forall HH')
  dsimp only [N] at Hfinal
  linarith only [Hfinal]

end KS.Stability
