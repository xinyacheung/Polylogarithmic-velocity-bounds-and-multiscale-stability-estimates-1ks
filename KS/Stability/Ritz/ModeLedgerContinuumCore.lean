import KS.Stability.Ritz.ModeLedgerShooting
import KS.Stability.Ritz.ModeLedgerHalfEnergy
import KS.Stability.Ritz.ModeLedgerActualProjected
import KS.Stability.Ritz.ModeLedgerMeasuredSchur
import KS.Stability.Ritz.ModeLedgerSchurCongr
import KS.Stability.Ritz.ModeLedgerWholeMargin
import KS.Stability.Ritz.FiniteHalfFields

open Set Metric MeasureTheory
namespace KS.Stability.RitzModeLedger
open RitzFiniteFields RitzGram

theorem continuum_core {r ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19)
    (rl : 99/100≤r) (ru : r≤1) (rt : r^3+ε*r=1)
    {p : ℝ×ℝ} (hp : p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    (odd : Bool) (g : ℝ → ℝ) (gm : Measurable g) (gi : MemLp g 2 ritzHalfMeasure) :
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let ζ := shotArg p
    let U := fun x => -1+(∑' n,shockSpatialLayer ε z ζ 0 n x).re
    let w := fun x => 1-3/20*(U x)^4
    let V := field z (ritzPotentialModes ε z ζ)
    let D := field z (ritzSecondModes ε z ζ)
    let E := ∫ x,(g x)^2 ∂ritzHalfMeasure
    let T := field z (t0 ε z ζ)
    let Y := field z (t1 ε z ζ)
    let b := shockRitzFreeRow V D odd
    let c := shockRitzFreeScalar V D odd
    let _l := fun i => field z (wt ε z ζ) (gridPoint i+1/256)-1/125
    let P := projected (coeff g)
    let R := remainder g
    let bE := localEnergy R
    let aE := energy (coeff g)
    let X := (∫ t,P t*(∫ s,shockRitzKernel T Y s t*R s ∂localMeasure) ∂localMeasure) -
        (∫ s,b s*R s ∂localMeasure)*(∫ s,b s*P s ∂localMeasure)/c
    (|X|≤(1.6*0.005547)*Real.sqrt bE*Real.sqrt aE) →
    (-(0.1:ℝ)*bE≤schurValue V D R odd) →
    (|schurValue V D g odd-schurValue V D (cutoff g) odd|≤0.003*E) →
    ∀ q : ℝ, |q-schurValue V D g odd|≤(1/10^6)*E →
      0.03*E≤(∫ x,w x*(g x)^2 ∂ritzHalfMeasure)+q := by
  intro z ζ U w V D E T Y b c l P R bE aE X mix comp tail q hq
  have zp : 0<z.re := by change 0<r/2;linarith
  obtain ⟨W,wc,hw,cap⟩ := actual_weight_extension ep small rl ru rt hp
  obtain ⟨cell,outer⟩ := physical_weight_floor ep small rl ru rt hp
  have floor (i : ℕ) (hi : i<4096) (x : ℝ) (hx : x∈Icc (gridPoint i) (gridPoint (i+1))) : l i≤W x := by
    have low : 0≤gridPoint i := by dsimp [gridPoint];positivity
    rw [hw x (low.trans hx.1)]
    apply (cell i hi).2
    simpa [gridPoint] using hx
  have part := half_weight_energy l gi wc cap floor (fun i hi => (cell i hi).1)
    (fun x hx => by rw [hw x (by linarith)];exact outer x hx)
  have wEq : (∫ x,W x*(g x)^2 ∂ritzHalfMeasure) = ∫ x,w x*(g x)^2 ∂ritzHalfMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    rw [hw x (le_of_lt hx)]
  obtain ⟨partition,weightedP,weighted⟩ := part
  rw [wEq] at weighted
  obtain ⟨rm,ri,off,zero⟩ := remainder_data g gm gi
  have pm := (projected_norm (coeff g)).1
  have ca (i : ℕ) (hi : i<4096) : (∫ s in (i:ℝ)*(1/128)..((i:ℝ)+1)*(1/128),R s)=0 := by
    simpa [R,gridPoint,div_eq_mul_inv] using zero i hi
  have bridge (h : ℝ → ℝ) (hm : Measurable h) (hi : MemLp h 2 ritzHalfMeasure) :
      schurValue V D h odd=measured T Y b c h :=
    schur_measured ε z ζ zp odd h hm hi (locally_integrable hi)
  have cg : Measurable (cutoff g) := gm.indicator measurableSet_Ioc
  have ci : MemLp (cutoff g) 2 ritzHalfMeasure :=
    gi.indicator (show MeasurableSet supportInterval from measurableSet_Ioc).nullMeasurableSet
  have cost := actual_projected ep small rl ru rt hp odd (coeff g)
  rw [bridge R rm ri] at comp
  have bm := (finite_rank_l2 ε z ζ zp odd).mono_measure local_measure_le
  have cont (m : RitzCoeffs) : Continuous (field z m) := by unfold field ritzFiniteEval;fun_prop
  have sp := restricted_split T Y b g c (cont _) (cont _) bm gi
  rw [bridge (cutoff g) cg ci] at tail
  exact whole_margin (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (integral_nonneg (fun _=>sq_nonneg _))
    partition weightedP weighted cost comp mix sp tail hq

end KS.Stability.RitzModeLedger
