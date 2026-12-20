import KS.Stability.Ritz.FiniteHalfFields
import KS.Stability.Ritz.ContinuousCosts
import KS.Stability.Ritz.SpaceTailPrice
import KS.Stability.Ritz.ActualHighModes
import KS.Stability.Ritz.PhysicalComplement
open Set MeasureTheory Metric
namespace KS.Stability.RitzGram
open RitzFiniteFields

theorem actual_complement_price {r ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ)) (odd:Bool) (g:ℝ→ℝ)
    (gm:Measurable g) (gi:MemLp g 2 ritzHalfMeasure)
    (off:∀ s>32,g s=0) (zero:∀ i:ℕ,i<4096→(∫ s in (i:ℝ)*(1/128)..((i:ℝ)+1)*(1/128),g s)=0) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let V:=field z (ritzPotentialModes ε z (shotArg p))
    let D:=field z (ritzSecondModes ε z (shotArg p))
    (-(1/10:ℝ)*(∫ s,(g s)^2 ∂ritzHalfMeasure)≤schurValue V D g odd) := by
  intro z V D
  let b:=shockRitzFreeRow V D odd
  let c:=shockRitzFreeScalar V D odd
  obtain ⟨vc,dc,_,_,_,_,_,_,_,_,di,ac⟩:=finite_half_fields ε z (shotArg p) (by change 0<r/2;linarith) odd
  obtain ⟨cap,iv,vp,_⟩:=actual_space_moments ep small rl ru rt hp
  have B:=(continuous_costs_at_argument ep small rl ru rt hp odd).2.1
  have E:(∫ s,(deriv b s)^2 ∂ritzHalfMeasure)≤0.842:=by
    rcases Bool.eq_false_or_eq_true odd with h|h
    · exact B.trans (by rw [h];norm_num)
    · exact B.trans (by rw [h];norm_num)
  have C:0.39≤c:=(rank_at_argument ep small rl ru rt hp odd).1
  have cp:0<c:=by linarith
  have loc (x:ℝ) (xp:0≤x):IntervalIntegrable g volume 0 x:=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le xp).mpr
    have I:=gi.mono_measure (Measure.restrict_mono_set (μ:=volume) (show Ioc (0:ℝ) x⊆Ioi 0 from fun _ h=>h.1))
    exact I.integrable (by norm_num)
  have K:=shock_ritz_physical_complement V D b g 4096 (h:=1/128) (c:=c) (d:=402)
    (by norm_num) cp (by norm_num) cap vc.measurable dc.measurable gm gi di loc iv
  have len:((4096:ℕ):ℝ)*(1/128)=32:=by norm_num
  have pay:=K (ac _) (by simpa only [len] using off) zero
  have dprice:(∫ s,(deriv b s)^2 ∂ritzHalfMeasure)/c≤3:=(div_le_iff₀ cp).mpr (by linarith only [E,C])
  apply le_trans _ pay
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun _=>sq_nonneg _))
  change -(1/10:ℝ)≤-((1/128)/2)^2*((∫ s in Ioi (0:ℝ),|V s| *s)+402+(∫ s,(deriv b s)^2 ∂ritzHalfMeasure)/c)
  linarith only [vp,dprice]
end KS.Stability.RitzGram
