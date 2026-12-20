import Mathlib.Analysis.Calculus.Deriv.Pow
import KS.Stability.ShockProfiles.SeriesReality
import KS.Stability.ShockProfiles.SeriesIntegratedWave
open Complex Real Filter Set
open scoped Topology
namespace KS.Stability
/-- Each real stable shooting trajectory of the spatial wave equation on
a collar of the right half-line. The two conditions at zero that select
an odd global connection are a separate finite shooting problem. -/
theorem shock_series_real_spatial_ode {ε : ℝ} (ep : 0≤ε) (small : ε≤1/100) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∀ ζ : ℂ, ‖ζ‖≤1/2 →
    let G := fun (j : ℕ) (x : ℝ) => (∑' n,shockSpatialLayer ε z ζ j n x).re
    let Φ := fun x => -1+G 0 x
    ∀ x∈Ioi (-Real.log 2),HasDerivAt Φ (G 1 x) x ∧ (∀ j,HasDerivAt (G j) (G (j+1) x) x) ∧
      2*G 3 x+2*ε*G 1 x+(Φ x)^2=1 ∧ G 4 x+ε*G 2 x+Φ x*G 1 x=0 := by
  obtain ⟨r,rl,ru,rt,solve⟩ := shock_series_integrated_wave ep small
  refine ⟨r,rl,ru,rt,?_⟩
  intro z ζ zp G Φ x hx
  let F := fun (j : ℕ) (y : ℝ) => ∑' n,shockSpatialLayer ε z ζ j n y
  have realF (j : ℕ) (y : ℝ) : star (F j y)=F j y := by dsimp only [F];rw [tsum_star];simp_rw [shock_series_real_layers]
  have lift (j : ℕ) (y : ℝ) : (G j y:ℂ)=F j y := Complex.conj_eq_iff_re.mp (realF j y)
  have D (y : ℝ) (hy : y∈Ioi (-Real.log 2)) (j : ℕ) : HasDerivAt (G j) (G (j+1) y) y :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt y ((solve ζ zp y hy).1 j)
  have PD : HasDerivAt Φ (G 1 x) x := by simpa only [Φ,Pi.add_apply,zero_add] using! (hasDerivAt_const x (-1:ℝ)).add (D x hx 0)
  have eqn (y : ℝ) (hy : y∈Ioi (-Real.log 2)) : 2*G 3 y+2*ε*G 1 y+(Φ y)^2=1 := by
    apply Complex.ofReal_injective
    push_cast
    dsimp only [Φ]
    push_cast
    simpa only [lift] using (show 2*F 3 y+2*(ε:ℂ)*F 1 y+(-1+F 0 y)^2=1 from (solve ζ zp y hy).2)
  have derivative := (((D x hx 3).const_mul 2).add ((D x hx 1).const_mul (2*ε))).add (PD.pow 2)
  have locally : (fun y=>2*G 3 y+2*ε*G 1 y+(Φ y)^2) =ᶠ[𝓝 x] (fun _=>1) :=
    by filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy;exact eqn y hy
  have zero := (derivative.congr_of_eventuallyEq locally.symm).unique (hasDerivAt_const x (1:ℝ))
  exact ⟨PD,D x hx,eqn x hx,by norm_num at zero;linarith only [zero]⟩

end KS.Stability