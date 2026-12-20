import KS.Stability.ShockProfiles.SeriesSmoothJets
import KS.Stability.ShockProfiles.SeriesQuadraticEquation
import KS.Stability.ShockProfiles.SeriesResonance
import KS.Stability.ShockProfiles.SeriesTrueAllDegrees
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Complex Real Filter Finset Set
namespace KS.Stability
/-- Uniform real diffusion and genuine complex shooting parameters for
the stable spatial ODE. Both endpoint jets and interior jets come from
one convergent series, including a neighbourhood left of zero. -/
theorem shock_series_integrated_wave {ε : ℝ} (ep : 0≤ε) (small : ε≤1/100) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∀ ζ : ℂ, ‖ζ‖≤1/2 →
    let F := fun (j : ℕ) (x : ℝ) => ∑' n,shockSpatialLayer ε z ζ j n x
    ∀ x∈Ioi (-Real.log 2), (∀ j,HasDerivAt (F j) (F (j+1) x) x) ∧
      2*F 3 x+2*(ε:ℂ)*F 1 x+(-1+F 0 x)^2=1 := by
  obtain ⟨r,rl,ru,rt,mass⟩ := shock_series_true_all_degrees ep small
  refine ⟨r,rl,ru,rt,?_⟩
  intro z ζ zp F x hx
  have rp : 0<r := by linarith
  have sc := Real.sq_sqrt (show 0≤3*r^2+4*ε by positivity)
  have zn : ‖z‖≤1.01 := by
    have H := Complex.sq_norm z
    change ‖z‖^2=r/2*(r/2)+(Real.sqrt (3*r^2+4*ε)/2)*(Real.sqrt (3*r^2+4*ε)/2) at H
    nlinarith only [H,sc,small,mul_nonneg (sub_nonneg.mpr ru) (show 0≤1+r by linarith),norm_nonneg z]
  have jets := shock_series_smooth_jets ε z ζ (show 0≤z.re by dsimp [z];positivity) (show z.re≤1 by dsimp [z];linarith) zn zp mass
  refine ⟨fun j=>(jets j x hx).2,?_⟩
  let S := fun j n=>shockSpatialLayer ε z ζ j n x
  have sums (j : ℕ) : HasSum (S j) (F j x) := (jets j x hx).1.hasSum
  have ode := (((sums 0).sub (sums 3)).sub ((sums 1).mul_left (ε:ℂ))).mul_left 2
  obtain ⟨null,nz⟩ := shock_series_resonance ep rp rt
  let L := fun n => 2*(S 0 n-S 3 n-(ε:ℂ)*S 1 n)
  change HasSum L (2*(F 0 x-F 3 x-(ε:ℂ)*F 1 x)) at ode
  have co (n : ℕ) : L n=∑ i : Fin n,S 0 i.val*S 0 (n-1-i.val) :=
    shock_series_quadratic_equation ε z ζ x null nz n
  have zero : L 0=0 := by rw [co];simp
  have next (n : ℕ) : L (n+1)=∑ i∈range (n+1),S 0 i*S 0 (n-i) := by
    rw [co,Nat.add_sub_cancel];exact Fin.sum_univ_eq_sum_range (fun i=>S 0 i*S 0 (n-i)) (n+1)
  have q := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (sums 0).summable.norm (sums 0).summable.norm
  have eq : 2*(F 0 x-F 3 x-(ε:ℂ)*F 1 x)=F 0 x*F 0 x := by
    rw [←ode.tsum_eq,ode.summable.tsum_eq_zero_add,zero,zero_add]
    simpa only [next,(sums 0).tsum_eq] using q.symm
  linear_combination -eq

end KS.Stability