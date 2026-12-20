import KS.Stability.FiniteIntervals.HLTerminalEnergy
import KS.Stability.FiniteIntervals.HLJointSlowJet
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Uniform terminal-slice mass for the true slow KS solution in its
fixed receiving frame. The first-jet cost uses the true old-unit scale L. -/
theorem finite_HL_true_terminal_slice :
    ∃ C : ℝ, 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p s x₀ r L J B : ℝ), 1≤L → 0<s → r^2≤1 → 0≤J →
      r^2*L≤L^(-(6/25:ℝ)) →
      let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
      (∀ t∈Icc (0:ℝ) 2,∀ y∈Icc (-1:ℝ) 1, |U t y|≤2 ∧ |deriv (U t) y|≤J*L) →
      (∫ t in (0:ℝ)..2,∫ y in (-1:ℝ)..1,(U t y)^2)≤B*L^(-(6/25:ℝ)) →
      (∫ y in (-(1/2):ℝ)..1/2,(U 2 y)^2)≤32*C*(2*B+12*J^2)*L^(-(6/25:ℝ)) := by
  obtain ⟨C,hC,ck⟩ := finite_HL_energy_cutoff_bound
  refine ⟨C,hC,?_⟩
  intro φ hφ p s x₀ r L J B hL hs hr hJ anti U cap mass
  have lp := zero_lt_one.trans_le hL
  let V := fun i : ℕ => fun t : ℝ => iteratedDeriv i (U t)
  let ν := (L^3)⁻¹
  let η := r^2/L
  have nv : ν∈Icc (0:ℝ) 1 := ⟨inv_nonneg.mpr (pow_nonneg lp.le _),(inv_le_one₀ (pow_pos lp _)).mpr (one_le_pow₀ hL)⟩
  have nh : η∈Icc (0:ℝ) 1 := ⟨div_nonneg (sq_nonneg r) lp.le,(div_le_one lp).mpr (hr.trans hL)⟩
  have pos (t : ℝ) (ht : t∈Icc (0:ℝ) 2) : 0<s+r^4*(L*t) := add_pos_of_pos_of_nonneg hs (mul_nonneg (by positivity) (mul_nonneg lp.le ht.1))
  have cj (i : ℕ) (hi : i≤4) : ContinuousOn (Function.uncurry (V i)) (Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1) :=
    (finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) pos i hi).congr (fun z _ => by cases z; rfl)
  have dx (i : ℕ) (hi : i<4) (t : ℝ) (ht : t∈Icc (0:ℝ) 2) (y : ℝ) (_ : y∈Icc (-1:ℝ) 1) :
      HasDerivAt (V i t) (V (i+1) t y) y := by
    have hc := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (pos t ht)
    simpa only [V,iteratedDeriv_succ] using (hc.differentiable_iteratedDeriv i (by exact_mod_cast hi) y).hasDerivAt
  have dt (t : ℝ) (ht : t∈Icc (0:ℝ) 2) (y : ℝ) (_ : y∈Icc (-1:ℝ) 1) :
      HasDerivAt (fun z => V 0 z y) (-(ν*V 4 t y)-η*V 2 t y-V 0 t y*V 1 t y) t := by
    simpa only [V,ν,η,iteratedDeriv_zero,iteratedDeriv_one,neg_mul] using
      hasDerivAt_finiteProtectedHLSlowVelocity_PDE φ hφ (p:=p) (x₀:=x₀) lp (pos t ht) y
  have caps (t : ℝ) (ht : t∈Icc (0:ℝ) 2) (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : |V 0 t y|≤2 ∧ |V 1 t y|≤J*L := by
    simpa only [V,iteratedDeriv_zero,iteratedDeriv_one] using cap t ht y hy
  have R := finite_HL_terminal_energy V ν η (J*L) C ck nv nh cj dx dt caps
  simp only [V,iteratedDeriv_zero] at R
  let γ := L^(-(6/25:ℝ))
  have rate : 1/L≤γ := by rw [one_div,←Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have price : (2*ν+η)*(J*L)^2=J^2*(2*(1/L)+r^2*L) := by dsimp [ν,η]; field_simp [lp.ne']
  rw [mul_assoc (4:ℝ) (2*ν+η) _,price] at R
  have p := mul_le_mul_of_nonneg_left (show 2*(1/L)+r^2*L≤3*γ by linarith only [rate,anti]) (sq_nonneg J)
  have fin := mul_le_mul_of_nonneg_left (show
      2*(∫ t in (0:ℝ)..2,∫ y in (-1:ℝ)..1,(U t y)^2)+4*(J^2*(2*(1/L)+r^2*L))≤
      (2*B+12*J^2)*γ by change _≤B*γ at mass; linarith only [p,mass]) (show 0≤32*C by linarith only [hC])
  exact R.trans (fin.trans_eq (by ring))
end KS.Stability
