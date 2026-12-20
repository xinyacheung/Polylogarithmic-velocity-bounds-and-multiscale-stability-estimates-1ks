import KS.Stability.Localization.TerminalCoreFromMean
import KS.Stability.Localization.TerminalSpacetimeMean
import KS.Stability.Localization.DissipationPhysical
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
set_option maxHeartbeats 1500000
/-- Uniform terminal square mass on the core of one true hyperbolic unit
box, from only its square/cubic spacetime mass. Applicable separately at
each center and fixed physical subscale of a late-time limit. -/
theorem local_terminal_true_box :
    ∃ C : ℝ, 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch x₀ r L a b : ℝ), 1≤L → b-a=1 →
      (∀ t∈Icc a b,0<epoch+r^4*(L*t)) →
      let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
      let ν := (L^3)⁻¹
      let η := r^2/L
      η^2≤4*ν →
      (∫ y in (-(1/2):ℝ)..1/2,(U b y)^2)≤C*((∫ t in a..b,∫ y in (-1:ℝ)..1,(U t y)^2)+
        (∫ t in a..b,∫ y in (-1:ℝ)..1,|U t y|^3)) := by
  obtain ⟨K,k1,ck⟩ := finite_HL_energy_cutoff_bound
  let C := 32*(9220+2*K)
  refine ⟨C,by dsimp only [C]; linarith only [k1],?_⟩
  intro φ hφ p epoch x₀ r L a b hL age pos U ν η budget
  have ab : a<b := by linarith
  have lp := zero_lt_one.trans_le hL
  have nv : 0<ν := inv_pos.mpr (pow_pos lp 3)
  have n1 : ν≤1 := (inv_le_one₀ (pow_pos lp 3)).mpr (one_le_pow₀ hL)
  have ep : 0≤η := div_nonneg (sq_nonneg r) lp.le
  let V := fun i : ℕ => fun t : ℝ => iteratedDeriv i (U t)
  have cj (i : ℕ) (hi : i≤4) : ContinuousOn (Function.uncurry (V i)) (Icc a b ×ˢ Icc (-1:ℝ) 1) :=
    (finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) pos i hi).congr (fun z _ => by cases z; rfl)
  have dx (i : ℕ) (hi : i<4) (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (_ : y∈Icc (-1:ℝ) 1) :
      HasDerivAt (V i t) (V (i+1) t y) y := by
    have hc := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (pos t ht)
    simpa only [V,iteratedDeriv_succ] using (hc.differentiable_iteratedDeriv i (by exact_mod_cast hi) y).hasDerivAt
  have dt (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (_ : y∈Icc (-1:ℝ) 1) :
      HasDerivAt (fun z => V 0 z y) (-(ν*V 4 t y)-η*V 2 t y-V 0 t y*V 1 t y) t := by
    simpa only [V,ν,η,iteratedDeriv_zero,iteratedDeriv_one,neg_mul] using
      hasDerivAt_finiteProtectedHLSlowVelocity_PDE φ hφ (p:=p) (x₀:=x₀) lp (pos t ht) y
  have P := local_terminal_spacetime_mean V ν η a b 4 K ab nv n1 ep budget (zero_le_one.trans k1) ck cj dx dt
  simp only [V,iteratedDeriv_zero,age,div_one] at P
  have cu : ContinuousOn (fun z : ℝ × ℝ => U z.1 z.2) (Icc a b ×ˢ Icc (-1:ℝ) 1) := by
    simpa only [V,iteratedDeriv_zero,Function.uncurry_def] using cj 0 (by decide)
  exact local_terminal_core_from_mean U a b K ab k1 ck cu P

end KS.Stability



