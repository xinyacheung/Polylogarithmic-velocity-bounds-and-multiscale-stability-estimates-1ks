import KS.Stability.Ritz.SchurCutRate
import KS.Stability.Ritz.SpaceRankTail
import KS.Stability.Ritz.SpaceTailPrice
import KS.Stability.Ritz.FiniteHalfFields
import KS.Stability.Ritz.ContinuousCosts
open Set MeasureTheory Metric
namespace KS.Stability.RitzGram
open RitzFiniteFields
theorem actual_space_schur_tail {r ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ)) (odd:Bool) (g:ℝ→ℝ)
    (gm:Measurable g) (gi:MemLp g 2 ritzHalfMeasure) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let V:=field z (ritzPotentialModes ε z (shotArg p))
    let D:=field z (ritzSecondModes ε z (shotArg p))
    let cut:=(Iic (32:ℝ)).indicator g
    |schurValue V D g odd-schurValue V D cut odd|≤0.003*(∫ s,(g s)^2 ∂ritzHalfMeasure) := by
  intro z V D cut
  obtain ⟨vc,dc,mom,_,_,_,_,_,_,bm,_,_⟩:=finite_half_fields ε z (shotArg p) (by change 0<r/2;linarith) odd
  have B:=(continuous_costs_at_argument ep small rl ru rt hp odd).1
  exact schur_cut_rate V D g odd gm gi vc dc mom (actual_space_moments ep small rl ru rt hp).2.2.2 bm
    (B.trans (by cases odd <;> norm_num)) (actual_space_rank_tail ep small rl ru rt hp odd)
    (rank_at_argument ep small rl ru rt hp odd).1
end KS.Stability.RitzGram