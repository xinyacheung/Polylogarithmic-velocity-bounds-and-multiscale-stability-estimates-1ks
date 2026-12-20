import KS.Stability.Ritz.FiniteRankNorm
import KS.Stability.Ritz.FiniteSourceFields
import KS.Stability.Ritz.ModeLedgerMass
import KS.Stability.Ritz.ModeLedgerScalar
import KS.Stability.Ritz.RootSchurTruncation
open Complex Finset Set MeasureTheory Metric
namespace KS.Stability.RitzFiniteFields

theorem rank_at_argument {r ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ)) (odd:Bool) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let V:=field z (ritzPotentialModes ε z (shotArg p))
    let D:=field z (ritzSecondModes ε z (shotArg p))
    let b:=shockRitzFreeRow V D odd
    0.39≤shockRitzFreeScalar V D odd ∧ MemLp b 2 ritzHalfMeasure ∧
      Real.sqrt (∫ s,(b s)^2 ∂ritzHalfMeasure)≤48 := by
  intro z V D b
  have pos : 1/3≤z.re:=by change 1/3≤r/2;linarith
  have zp:0<z.re:=by linarith
  have C:= (RitzModeLedger.physical_scalar_error ep small rl ru rt hp odd).2
  have EQ:=finite_scalar ε z (shotArg p) zp odd
  refine ⟨?_,finite_rank_l2 ε z (shotArg p) zp odd,?_⟩
  · rw [EQ];exact C
  apply finite_rank_norm ε z (shotArg p) pos odd
  · have H:=RitzModeLedger.physical_quotient_mass ep small rl ru rt hp true
    apply le_trans _ H
    apply sum_le_sum;intro n _;apply sum_le_sum;intro k _
    unfold t0
    exact (norm_add_le ..).trans_eq (by rw [norm_mul];norm_num [z])
  · exact RitzModeLedger.physical_quotient_mass ep small rl ru rt hp false

noncomputable def schurValue (V D g:ℝ→ℝ) (odd:Bool) : ℝ :=
  let μ:=ritzHalfMeasure
  let R:=fun x=>∫ s,ritzRamp x s*g s ∂μ
  let G:=fun x=>∫ s,ritzStep x s*g s ∂μ
  (∫ x,V x*(R x)^2 ∂μ)+(∫ x,D x*(G x)^2 ∂μ)-
      (∫ s,shockRitzFreeRow V D odd s*g s ∂μ)^2/shockRitzFreeScalar V D odd

/-- Order 32 to the entire selected shooting profile, in both parity
sectors, on one and the same curvature. -/
theorem actual_shooting_high_modes {ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∃ p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ),
    let U:=fun y:ℝ=> -1+(∑' n,shockSpatialLayer ε z (shotArg p) 0 n y).re
    let F:=fun (q j:ℕ) (x:ℝ)=>iteratedDeriv j (fun y=>(U y)^q) x
    let V:=fun x=> -(3/40)*F 4 4 x-F 1 1 x/2+(3/40)*F 5 1 x-(3/40)*ε*F 4 2 x
    let D:=fun x=>(3/10)*F 4 2 x
    let v:=field z (ritzPotentialModes ε z (shotArg p))
    let d:=field z (ritzSecondModes ε z (shotArg p))
    (∑' n,shockSpatialLayer ε z (shotArg p) 0 n 0).re=1 ∧
    (∑' n,shockSpatialLayer ε z (shotArg p) 2 n 0).re=0 ∧
    ∀ (g:ℝ→ℝ) (odd:Bool), Measurable g → MemLp g 2 ritzHalfMeasure →
      0.38≤shockRitzFreeScalar V D odd ∧
      |schurValue V D g odd-schurValue v d g odd|≤(1/10^6)*(∫ s,(g s)^2 ∂ritzHalfMeasure) := by
  obtain ⟨r,rl,ru,rt,p,hp,h0,h2,H⟩:=ShotIntegerCertificate.actual_shooting_schur_truncation ep small
  refine ⟨r,rl,ru,rt,?_⟩;intro z
  refine ⟨p,hp,?_⟩;intro U F V D v d
  refine ⟨h0,h2,?_⟩
  intro g odd gm gi
  let S:=truncJet ε z (shotArg p)
  let Vn:=fun x=> -(3/40)*S 4 4 x-S 1 1 x/2+(3/40)*S 5 1 x-(3/40)*ε*S 4 2 x
  let Dn:=fun x=>(3/10)*S 4 2 x
  have ev:v=Vn:=funext (fun x=>(finite_source_fields ε z (shotArg p) x).1)
  have ed:d=Dn:=funext (fun x=>(finite_source_fields ε z (shotArg p) x).2.1)
  let b:=shockRitzFreeRow v d odd
  let bn:=Real.sqrt (∫ s,(b s)^2 ∂ritzHalfMeasure)
  let c:=shockRitzFreeScalar v d odd
  let e:ℝ:=16/10^12
  obtain ⟨hb,bi,hn⟩:=rank_at_argument ep small rl ru rt hp odd
  change 0.39≤c at hb
  change MemLp b 2 ritzHalfMeasure at bi
  change bn≤48 at hn
  have K:=H g odd 0.38 gm gi (by norm_num)
  change MemLp (shockRitzFreeRow Vn Dn odd) 2 ritzHalfMeasure →
    0.38+e≤shockRitzFreeScalar Vn Dn odd →
    0.38≤shockRitzFreeScalar V D odd ∧
    |schurValue V D g odd-schurValue Vn Dn g odd|≤
      (11/10^15+e*(2*Real.sqrt (∫ s,(shockRitzFreeRow Vn Dn odd s)^2 ∂ritzHalfMeasure)+e)/0.38+
      (Real.sqrt (∫ s,(shockRitzFreeRow Vn Dn odd s)^2 ∂ritzHalfMeasure))^2*e/(0.38*shockRitzFreeScalar Vn Dn odd))*(∫ s,(g s)^2 ∂ritzHalfMeasure) at K
  rw [←ev,←ed] at K
  obtain ⟨cs,bd⟩:=K bi (show 0.38+e≤c by dsimp [e];linarith)
  refine ⟨cs,bd.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg (fun _=>sq_nonneg _)))⟩
  change 11/10^15+e*(2*bn+e)/0.38+bn^2*e/(0.38*c)≤1/10^6
  have bp:0≤bn:=Real.sqrt_nonneg _
  have sq:bn^2≤48^2:=sq_le_sq₀ bp (by norm_num) |>.mpr hn
  have den:0<0.38*c:=by linarith only [hb]
  have term:bn^2*e/(0.38*c)≤1/3000000:=by
    apply (div_le_iff₀ den).mpr;dsimp [e];linarith
  have sum:11/10^15+e*(2*bn+e)/0.38≤1/3000000:=by
    calc 11/10^15+e*(2*bn+e)/0.38 ≤ 11/10^15+e*(2*(48:ℝ)+e)/0.38 := by
           have en:0≤e:=by norm_num [e]
           gcongr
         _ ≤ _ := by norm_num [e]
  calc _≤1/3000000+1/3000000:=add_le_add sum term
       _≤_:=by norm_num
end KS.Stability.RitzFiniteFields
