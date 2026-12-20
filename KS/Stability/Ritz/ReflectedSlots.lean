import KS.Stability.Ritz.CorrectedWaveSchur
import KS.Stability.Ritz.ResidualAtArgument
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
/-- The selected odd whole-line profile has precisely the true
positive-side slots used in the modal truncation. Exact for all x>0. -/
theorem shock_ritz_reflected_slots (q:ℝ→ℝ) (ε:ℝ) {x:ℝ} (xp:0<x):
    let U:=shockExtend (-1) q
    let P:=fun p:ℕ=>fun y=>(q y)^p
    let F:=fun p j=>iteratedDeriv j (P p) x
    let D:=(3/10:ℝ)*iteratedDeriv 2 (fun y=>(U y)^4) x
    let V0:= -(3/40:ℝ)*iteratedDeriv 4 (fun y=>(U y)^4) x-(1/2:ℝ)*deriv U x+(3/40:ℝ)*deriv (fun y=>(U y)^5) x
    V0-(ε/4)*D= -(3/40)*F 4 4-F 1 1/2+(3/40)*F 5 1-(3/40)*ε*F 4 2 ∧ D=3/10*F 4 2:=by
  intro U P F D V0
  have eq : U=ᶠ[𝓝 x] q:=by
    filter_upwards [Ioi_mem_nhds xp] with y hy
    exact ite_eq_right (not_lt.mpr hy.le)
  have ex (p j:ℕ):iteratedDeriv j (fun y=>(U y)^p) x=F p j:=by
    have H:(fun y=>(U y)^p)=ᶠ[𝓝 x] (fun y=>(q y)^p):=eq.mono (fun y h=>congrArg (fun z:ℝ=>z^p) h)
    exact H.iteratedDeriv_eq j
  have dx : deriv U x=F 1 1:=by simpa only [F,P,pow_one,iteratedDeriv_one] using eq.deriv_eq
  have five : deriv (fun y=>(U y)^5) x=F 5 1:=by simpa only [iteratedDeriv_one] using ex 5 1
  dsimp only [V0,D];rw [ex 4 4,ex 4 2,dx,five];constructor <;> ring
end KS.Stability
