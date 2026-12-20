import KS.Stability.SeparatedScales.PolylogPhysicalPathClock
import KS.Stability.SeparatedScales.PolylogPathTimeGrid
import KS.Stability.SeparatedScales.PolylogUnitHeightOscillation
open Set MeasureTheory Filter
open scoped NNReal
namespace KS.Stability
/-- Uniform physical oscillation on every fixed spatial box and every
receiving time in the large-amplitude regime. The remaining analytic
input is the true one-step Hopf--Lax residual on the physical window. -/
theorem polylog_physical_height_oscillation (C B L : ℝ) (cp : 0≤C) (bp : 0≤B) (lp : 0≤L) :
    ∃ K : ℝ,0≤K ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (M T : ℝ),1≤M →
    Real.log (2+M*T)≤M^(1/32:ℝ) →
    let h := 2/M
    let H := physicalKSHeight φ hφ
    (∀ s∈Icc 2 T,∀ x,|physicalKSHeightSlope φ hφ s x|≤M) →
    (∀ s∈Icc (2:ℝ) 4,∀ x,|physicalKSHeightSlope φ hφ s x|≤B) →
    (∀ s∈Icc 2 (T-h),∀ y,|H (s+h) y-sInf (range (fun x => H s x+(y-x)^2/(2*h)))|≤C*M^(7/8:ℝ)) →
    ∀ t∈Icc (2:ℝ) T,∀ x y,|y-x|≤L → |H t y/M-H t x/M|≤K*M^(-(1/32:ℝ)) := by
  obtain ⟨K,kp,rule⟩ := polylog_unit_height_oscillation C B L cp bp lp
  refine ⟨max K (B*L),kp.trans (le_max_left ..),?_⟩
  intro φ hφ M T big logcap h H cap start err t ht x y close
  have mp := zero_lt_one.trans_le big
  have hp : 0<h := by dsimp only [h]; positivity
  have h2 : h≤2 := (div_le_iff₀ mp).mpr (by linarith)
  have fac : 0≤M^(-(1/32:ℝ)) := Real.rpow_nonneg mp.le _
  rcases le_or_gt (2+h) t with late|early
  · obtain ⟨s,N,slow,sfast,last,clock,allTimes⟩ := polylog_path_time_grid M t T mp late ht.2
    have inM (i : ℕ) (hi : i<N+1) : s+(i:ℝ)*h∈Icc 2 T := ⟨(allTimes i hi.le).1,(allTimes i hi.le).2.trans ht.2⟩
    have grid := polylog_physical_path_clock φ hφ s M T C (C*M^(7/8:ℝ)) B N (by linarith) mp cp (by positivity) le_rfl clock
      (fun i hi x => cap _ (inM i hi) x) (start s ⟨slow,by linarith⟩)
      (fun i hi y => by
        have next := (allTimes (i+1) (by omega)).2.trans ht.2
        have order : s+(i:ℝ)*h≤T-h := by push_cast at next; linarith only [next]
        have e := err _ ⟨(inM i hi).1,order⟩ y
        simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using e)
    have price := rule M T _ big le_rfl logcap (H t) (by
      intro u v
      simpa only [H,last,h] using grid u v) x y close
    exact price.trans (mul_le_mul_of_nonneg_right (le_max_left ..) fac)
  · let Der := fun z => (physicalKSHeight_derivative_laws φ hφ (show 0<t by linarith only [ht.1]) z).1
    have lc : LipschitzWith (⟨B,bp⟩ : ℝ≥0) (H t) := by
      apply lipschitzWith_of_nnnorm_deriv_le (fun z => (Der z).differentiableAt)
      intro z; rw [(Der z).deriv]; exact_mod_cast (start t ⟨ht.1,by linarith⟩ z)
    have Lc : |H t y-H t x|≤B*|y-x| := lc.dist_le_mul y x
    have pow : M⁻¹≤M^(-(1/32:ℝ)) := by
      rw [←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le big (by norm_num)
    rw [←sub_div,abs_div,abs_of_pos mp,div_eq_mul_inv]
    exact (mul_le_mul (Lc.trans (mul_le_mul_of_nonneg_left close bp)) pow (inv_nonneg.mpr mp.le) (mul_nonneg bp lp)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) fac)

end KS.Stability