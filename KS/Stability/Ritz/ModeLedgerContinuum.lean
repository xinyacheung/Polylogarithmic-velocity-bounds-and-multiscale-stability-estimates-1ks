import KS.Stability.Ritz.ModeLedgerContinuumCore
import KS.Stability.Ritz.ModeLedgerHalfEnergy
import KS.Stability.Ritz.ModeLedgerActualProjected
import KS.Stability.Ritz.ModeLedgerMeasuredSchur
import KS.Stability.Ritz.ModeLedgerSchurCongr
import KS.Stability.Ritz.ModeLedgerWholeMargin
import KS.Stability.Ritz.ActualMixedPrice
import KS.Stability.Ritz.ActualComplementPrice
import KS.Stability.Ritz.SpaceSchurTail

open Set Metric MeasureTheory
namespace KS.Stability.RitzModeLedger
open RitzFiniteFields RitzGram

theorem continuum_at_argument {r ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19)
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
    ∀ q : ℝ, |q-schurValue V D g odd|≤(1/10^6)*E →
      0.03*E≤(∫ x,w x*(g x)^2 ∂ritzHalfMeasure)+q := by
  intro z ζ U w V D E q hq
  let T := field z (t0 ε z ζ)
  let Y := field z (t1 ε z ζ)
  let b := shockRitzFreeRow V D odd
  let c := shockRitzFreeScalar V D odd
  let l := fun i => field z (wt ε z ζ) (gridPoint i+1/256)-1/125
  let P := projected (coeff g)
  let R := remainder g
  let bE := localEnergy R
  let aE := energy (coeff g)
  let X := (∫ t,P t*(∫ s,shockRitzKernel T Y s t*R s ∂localMeasure) ∂localMeasure) -
      (∫ s,b s*R s ∂localMeasure)*(∫ s,b s*P s ∂localMeasure)/c
  have zp : 0<z.re := by change 0<r/2;linarith
  obtain ⟨rm,ri,off,zero⟩ := remainder_data g gm gi
  have pm := (projected_norm (coeff g)).1
  have ca (i : ℕ) (hi : i<4096) : (∫ s in (i:ℝ)*(1/128)..((i:ℝ)+1)*(1/128),R s)=0 := by
    simpa [R,gridPoint,div_eq_mul_inv] using zero i hi
  have mEq : volume.restrict (Ioc (0:ℝ) 32) = localMeasure := by simp [localMeasure,shockRitzCellMeasure]
  have mLe : volume.restrict (Ioc (0:ℝ) 32) ≤ ritzHalfMeasure := by rw [mEq];exact local_measure_le
  have re : IntervalIntegrable (fun x=>(R x)^2) volume 0 32 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ)≤32)).mpr
    exact ri.integrable_sq.mono_measure mLe
  have mix := actual_mixed_price ep small rl ru rt hp odd R P
    (pm.mono_measure mLe) (locally_integrable ri 32 (by norm_num)) re ca
  rw [mEq] at mix
  change |X|≤(1.6*0.005547)*Real.sqrt bE*Real.sqrt (localEnergy (projected (coeff g))) at mix
  rw [local_projected_norm] at mix
  have C := actual_complement_price ep small rl ru rt hp odd R rm ri off ca
  rw [remainder_square] at C
  change -(1/10:ℝ)*bE≤schurValue V D R odd at C
  rw [show (1/10:ℝ)=0.1 by norm_num] at C
  have H := actual_space_schur_tail ep small rl ru rt hp odd g gm gi
  change |schurValue V D g odd-schurValue V D ((Iic (32:ℝ)).indicator g) odd|≤0.003*E at H
  rw [half_cutoff_agrees g V D odd] at H
  exact continuum_core ep small rl ru rt hp odd g gm gi mix C H q hq

end KS.Stability.RitzModeLedger