import KS.Stability.Ritz.UniformJets
import KS.Stability.Ritz.PowerValues
import KS.Stability.ShockProfiles.SeriesReality
open Complex Set Filter
open scoped Topology
namespace KS.Stability
theorem ritz_physical_power_jets (ε : ℝ) (z ζ : ℂ) (zp : 0≤z.re) (z1 : z.re≤1)
    (zcap : ‖z‖≤101/100) (cap : ‖ζ‖≤1/2)
    (bound : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n) (p : ℕ) :
    let l:=ritzTrueLayer ε z ζ
    let P:=fun x : ℝ=>(-1+(∑' n,shockSpatialLayer ε z ζ 0 n x).re)^p
    let J:=fun j x=>(∑' n,RitzMode.value (RitzMode.powerLayer l p n) x j).re
    ∀ j : ℕ,∀ x∈Ioi (-Real.log 2),iteratedDeriv j P x=J j x := by
  intro l P J
  have U:=ritz_uniform_power_jets ε z ζ zp z1 zcap cap bound p
  have F:=shock_series_smooth_jets ε z ζ zp z1 (by convert zcap using 1; norm_num) cap bound
  intro j
  induction j with
  | zero =>
    intro x hx
    have B : Summable (fun n=>‖RitzMode.value (l n) x 0‖) := by
      apply (summable_nat_add_iff 1).mp
      simpa only [l,ritz_true_layer_value] using (F 0 x hx).1.norm
    have A:=B.of_norm.sum_add_tsum_nat_add 1
    have base : ∑' n,RitzMode.value (l n) x 0 = -1+∑' n,shockSpatialLayer ε z ζ 0 n x := by
      rw [←A,Finset.sum_range_one]
      rw [show RitzMode.value (l 0) x 0= -1 by simp [l,ritzTrueLayer,RitzMode.value,RitzMode.eval]]
      exact congrArg (fun w : ℂ=> -1+w) (tsum_congr (fun n=>ritz_true_layer_value ε z ζ n 0 x))
    have R : star (∑' n,shockSpatialLayer ε z ζ 0 n x)=∑' n,shockSpatialLayer ε z ζ 0 n x := by rw [tsum_star];simp_rw [shock_series_real_layers]
    have lift:=Complex.conj_eq_iff_re.mp R
    dsimp only [J,P,iteratedDeriv_zero]
    rw [(RitzMode.value_power l x B p).2,base,←lift]
    norm_cast
  | succ j ih =>
    intro x hx
    have D : HasDerivAt (J j) (J (j+1) x) x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (U j x hx).2
    rw [iteratedDeriv_succ]
    apply (D.congr_of_eventuallyEq _).deriv
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact ih y hy

end KS.Stability
