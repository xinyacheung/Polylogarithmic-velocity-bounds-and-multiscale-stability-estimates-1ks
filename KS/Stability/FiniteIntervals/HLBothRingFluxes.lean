import KS.Stability.FiniteIntervals.HLRingFluxBound
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Uniform amplitude of each of the two ring fluxes after fixing R. The
absolute sign used to price the mean pressure requires no new constant. -/
theorem finite_HL_both_ring_fluxes (R eps : ℝ) (hR : 2≤R) :
    ∃ B : ℝ, 1≤B ∧ ∀ (u psix : ℝ → ℝ) (x m V D r L temp σ : ℝ),
      1≤L → 0<temp → 1/L≤temp → temp≤1 → r^2≤1 → |σ|≤1 →
      |m|≤R → |u x-m|≤R → |psix x-m|≤R → |V|≤R → |D|≤R →
      |deriv u x/L|≤R → |iteratedDeriv 2 u x/L^2|≤R → |iteratedDeriv 3 u x/L^3|≤R →
      let ν := (L^3)⁻¹
      let η := r^2/L
      let J := hLPressureFlux u psix x m V D ν η eps temp
      let Q := finiteProtectedHLEntropyFlux (u x) m-finiteProtectedHLEntropyStress u ν η m x-m*V/2
      |temp*((u x-m)^2-V)/2|+|temp*Q-J|≤B ∧
        |ν*σ*D*iteratedDeriv 2 u x+η*σ*D*(u x-m)|≤B := by
  obtain ⟨K,hK,rule⟩ := finite_HL_ring_flux_bound R eps hR
  refine ⟨max 1 (max K (2*R^2)),le_max_left ..,?_⟩
  intro u psix x m V D r L temp σ hL hp lo hi hr hs hm hv hx hV hD h₁ h₂ h₃ ν η J Q
  have H := rule u psix x m V D r L temp hL hp lo hi hr hm hv hx hV hD h₁ h₂ h₃
  change |J|+|Q|+|((u x-m)^2-V)/2|≤K at H
  have small (z : ℝ) : |temp*z|≤|z| := by
    rw [abs_mul,abs_of_pos hp]; exact mul_le_of_le_one_left (abs_nonneg _) hi
  constructor
  · apply le_trans _ ((le_max_left K (2*R^2)).trans (le_max_right ..))
    rw [mul_div_assoc]
    linarith only [small (((u x-m)^2-V)/2),small Q,abs_sub (temp*Q) J,H]
  · have lpos : 0<L := lt_of_lt_of_le zero_lt_one hL
    have sc : |1/L|≤1 := by rw [abs_of_pos (one_div_pos.mpr lpos)]; exact (div_le_iff₀ lpos).mpr (by linarith)
    have eta : |η|≤1 := by
      dsimp only [η]; rw [abs_of_nonneg (div_nonneg (sq_nonneg _) lpos.le)]
      exact (div_le_iff₀ lpos).mpr (by linarith)
    have J₂ : |ν*iteratedDeriv 2 u x|≤R := by
      rw [show ν*iteratedDeriv 2 u x=(1/L)*(iteratedDeriv 2 u x/L^2) by dsimp only [ν]; ring,abs_mul]
      exact (mul_le_mul sc h₂ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have S := mul_le_mul hs hD (abs_nonneg _) zero_le_one
    rw [←abs_mul,one_mul] at S
    have E := mul_le_mul eta hv (abs_nonneg _) zero_le_one
    rw [←abs_mul,one_mul] at E
    apply le_trans _ ((le_max_right K (2*R^2)).trans (le_max_right ..))
    have Z := mul_le_mul S J₂ (abs_nonneg _) (by linarith : 0≤R)
    have T := mul_le_mul S E (abs_nonneg _) (by linarith : 0≤R)
    rw [←abs_mul] at Z T
    rw [show ν*σ*D*iteratedDeriv 2 u x+η*σ*D*(u x-m)=(σ*D)*(ν*iteratedDeriv 2 u x)+(σ*D)*(η*(u x-m)) by ring]
    apply (abs_add_le ..).trans; nlinarith only [Z,T]
end KS.Stability
