import KS.Stability.Ritz.ModeLedgerTransfer
import KS.Stability.Ritz.ModeLedgerRowTransfer
import KS.Stability.Ritz.ModeLedgerScalar
import KS.Stability.Ritz.FiniteRankData

open Metric
namespace KS.Stability.RitzModeLedger

/-- The certified finite form on the actual finite shooting fields, for both
parities and every real 4096-vector. The weight reserves the 1/125 subcell margin. -/
theorem actual_finite_form {r ε : ℝ} (e0 : 0 ≤ ε) (eu : ε ≤ 1/10^19)
    (rl : 99/100 ≤ r) (ru : r ≤ 1) (rt : r^3+ε*r=1)
    {u : ℝ × ℝ} (hu : u ∈ closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    (odd : Bool) (f : ℕ → ℝ) :
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let field := fun A x => (ritzFiniteEval z (A ε z (shotArg u)) x).re
    let F := fun (i : ℕ) => RitzFiniteFields.channel (i/128)
      (field RitzFiniteFields.t0) (field RitzFiniteFields.t1) (field RitzFiniteFields.wt)
    let w := fun i => F i 3 - 1/125
    let b := fun i => (if odd then F i 0 + ((i:ℝ)/128)*F i 1 else F i 1) * Real.sqrt 128
    let c := ∑ n ∈ Finset.range 33, ∑ k : Fin (n+1), scalarTerm ε z (shotArg u) odd n k.val
    (-(0.00075:ℝ)*energy f ≤ (47/50)*diag w f + triangle (fun i => F i 0)
      (fun i => F i 1) (fun i => F i 2) f - (line b f)^2/c) := by
  intro z field F w b c
  have H (i : ℕ) (hi : i<4096) :
      let a := nominalRow odd i
      |F i 0-ritzNominal a.x| ≤ 3/10^9 ∧ |F i 1-ritzNominal a.y| ≤ 12/10^10 ∧
      |F i 2-ritzNominal a.z| ≤ 3/10^9 ∧ |w i-ritzNominal a.w| ≤ 5/10^9 ∧
      |b i-ritzNominal a.b| ≤ 5/10^7 := by
    obtain ⟨out,h,err⟩ := physical_field_error e0 eu rl ru rt hu ⟨i,hi⟩
    exact row_transfer ⟨i,hi⟩ odd out (F i) h err
  obtain ⟨cs,cp⟩ := physical_scalar_error e0 eu rl ru rt hu odd
  exact finite_transfer odd f _ _ _ w b c (fun i hi => (H i hi).1)
    (fun i hi => (H i hi).2.1) (fun i hi => (H i hi).2.2.1)
    (fun i hi => (H i hi).2.2.2.1) (fun i hi => (H i hi).2.2.2.2) cs cp

/-- The rank subtraction uses the cell coefficients of the single physical
free row and its own physical free scalar in the matching parity sector. -/
theorem actual_integral_form {r ε : ℝ} (e0 : 0 ≤ ε) (eu : ε ≤ 1/10^19)
    (rl : 99/100 ≤ r) (ru : r ≤ 1) (rt : r^3+ε*r=1)
    {u : ℝ × ℝ} (hu : u ∈ closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    (odd : Bool) (f : ℕ → ℝ) :
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let field := fun A => RitzFiniteFields.field z (A ε z (shotArg u))
    let V := field ritzPotentialModes
    let D := field ritzSecondModes
    let F := fun (i : ℕ) => RitzFiniteFields.channel (i/128)
      (field RitzFiniteFields.t0) (field RitzFiniteFields.t1) (field RitzFiniteFields.wt)
    let w := fun i => F i 3 - 1/125
    let b := fun (i : ℕ) => (∫ t : ℝ in 0..(1/128:ℝ), shockRitzFreeRow V D odd ((i:ℝ)/128+t)) * Real.sqrt 128
    (-(0.00075:ℝ)*energy f ≤ (47/50)*diag w f + triangle (fun i => F i 0)
      (fun i => F i 1) (fun i => F i 2) f - (line b f)^2/(shockRitzFreeScalar V D odd)) := by
  intro z field V D F w b
  have zp : 0 < z.re := by change 0<r/2; linarith
  have C := RitzFiniteFields.finite_scalar ε z (shotArg u) zp odd
  have B (i : ℕ) : b i = (if odd then F i 0+((i:ℝ)/128)*F i 1 else F i 1)*Real.sqrt 128 := by
    change (∫ t : ℝ in 0..(1/128:ℝ), shockRitzFreeRow V D odd ((i:ℝ)/128+t)) * _ = _
    rw [RitzFiniteFields.finite_rank_cell ε z (shotArg u) zp ((i:ℝ)/128) odd]
    rfl
  rw [funext B,C]
  exact actual_finite_form e0 eu rl ru rt hu odd f

end KS.Stability.RitzModeLedger