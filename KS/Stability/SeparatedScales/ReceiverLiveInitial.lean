import KS.Stability.SeparatedScales.ReceiverClockWidth
import KS.Stability.Flanks.JumpShortSource
import KS.Stability.Flanks.ShapeCutoff
import KS.Stability.FiniteIntervals.HLTrueFlankAnchors
import KS.Stability.Ritz.ModeLedgerFrozenReference
open Set MeasureTheory SchwartzMap
namespace KS.Stability

/-- On every actual closed short-layer time the entire named squared-cutoff
comparison energy has a uniform initial price for any phase. The measured
macro midpoint, the signed jump and its positive floor use the same two wings. -/
theorem separated_scale_receiver_live_initial {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    {j short:PhysicalFiniteHeightLayer φ hφ} {s last h V E K t y rad a₀:ℝ}
    (src:MacroFlankShortSource j short s last h V E K) (ht:t∈Icc short.a short.b)
    (vp:0≤V) (rp:0<rad) (floor:0<a₀) (small:a₀≤V)
    (left:j.u≤y-2*rad) (right:y+2*rad≤j.v)
    {Φ Ct} (F:RitzModeLedger.FrozenReference Φ Ct):
    let z:=y+j.speed*(t-j.epoch)
    let U:=physicalKSHeightSlope φ hφ t
    let m:=physicalTwoFlankCenter φ hφ rad rp t z
    let A:=physicalTwoFlankHalfJump φ hφ rad rp t z
    let aRef:=max (a₀/4) A
    let k:=aRef^(1/3:ℝ)
    let ψ:=macroFlankShapeCutoff rad z
    |m-j.speed|+|A|≤V ∧ aRef≤V ∧ ∀ ξ:ℝ,let profile:=fun x=>m+k^3*Φ (k*(x-ξ))
      (∀ x,ψ x≠0 → |U x-profile x|≤(2+31/25:ℝ)*V) ∧
      ∀ c d:ℝ,c≤d → (∫ x in c..d,(ψ x)^2*(U x-profile x)^2/2)≤2*(2+31/25:ℝ)^2*V^2*rad := by
  intro z U m A aRef k ψ
  have tp:=src.positive.trans_le ht.1
  have raw(x:ℝ)(hx:|x-z|≤2*rad): |U x-j.speed|≤V:=by
    let w:=x-j.speed*(t-j.epoch)
    have wy:w∈Icc j.u j.v:=by
      obtain ⟨hl,hu⟩:=abs_le.mp hx
      dsimp only [w,z] at *
      constructor <;> linarith only [left,right,hl,hu]
    have ip:w∈Icc short.u short.v:=by rwa [src.lower,src.upper]
    have B:=src.cap t ht w ip
    simpa only [physicalKSGalileanVelocity,src.speed,src.epoch,w,sub_add_cancel] using B
  obtain ⟨x,hx,y,hy,xa,ya⟩:=finite_HL_true_flank_anchors φ hφ tp rp z
  have Hx:=raw x (abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2,rp]⟩)
  have Hy:=raw y (abs_le.mpr ⟨by linarith only [hy.1,rp],by linarith only [hy.2]⟩)
  change U x=m+A at xa
  change U y=m-A at ya
  rw [xa] at Hx;rw [ya] at Hy
  obtain ⟨l₁,l₂⟩:=abs_le.mp Hx
  obtain ⟨r₁,r₂⟩:=abs_le.mp Hy
  have bound : |m-j.speed|+|A|≤V:=by
    rcases le_or_gt 0 (m-j.speed) with u|u <;> rcases le_or_gt 0 A with v|v <;>
      simp_all only [abs_of_nonneg,abs_of_nonpos,le_of_lt] <;> linarith only [l₁,l₂,r₁,r₂]
  have aa : aRef≤V:=max_le (by linarith only [small,floor]) (by linarith only [bound,abs_nonneg (m-j.speed),le_abs_self A])
  have ap : 0<aRef:=(by positivity : 0<a₀/4).trans_le (le_max_left ..)
  have cube : k^3=aRef:=by dsimp only [k];rw [←Real.rpow_natCast _ 3,←Real.rpow_mul ap.le];norm_num
  have psi (x:ℝ):ψ x=hLUnitBump ((x-z)/rad):=by rw [div_eq_inv_mul];rfl
  have off(q:ℝ)(hq:2< |q|):hLUnitBump q=0:=hLUnitBump.zero_of_le_dist (by change 2≤dist q 0;simpa only [Real.dist_eq,sub_zero] using hq.le)
  refine ⟨bound,aa,?_⟩
  intro ξ profile
  have err(x:ℝ)(used:ψ x≠0): |U x-profile x|≤(2+31/25:ℝ)*V:=by
    have where' : |x-z|≤2*rad:=le_of_not_gt (fun e=>used (by rw [psi];apply off;rw [abs_div,abs_of_pos rp,lt_div_iff₀ rp];exact e))
    have step : U x-profile x=(U x-j.speed)-(m-j.speed)-aRef*Φ (k*(x-ξ)):=by dsimp only [profile];rw [cube];ring
    rw [step]
    have Q:=mul_le_mul_of_nonneg_left (F.amplitude (k*(x-ξ))) ap.le
    have Q':=mul_le_mul_of_nonneg_right aa (by norm_num : (0:ℝ)≤31/25)
    have tri:=abs_sub ((U x-j.speed)-(m-j.speed)) (aRef*Φ (k*(x-ξ)))
    rw [abs_mul,abs_of_pos ap] at tri
    nlinarith only [tri,abs_sub (U x-j.speed) (m-j.speed),raw x where',bound,abs_nonneg A,Q,Q']
  refine ⟨err,?_⟩
  intro c d cd
  let L:=(2+31/25:ℝ)*V
  have L0:0≤L:=by dsimp only [L];positivity
  have uc:Continuous U:=(physicalKSHeightSlope_space_contDiff_four φ hφ tp).continuous
  have pc:Continuous profile:=continuous_const.add (continuous_const.mul (F.regular.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  have qc:Continuous ψ:=(show ContDiff ℝ 1 (hLUnitBump:ℝ→ℝ) from hLUnitBump.contDiff).continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have cmp(x:ℝ):(ψ x)^2*(U x-profile x)^2/2≤(ψ x)^2*(L^2/2):=by
    by_cases zero:ψ x=0
    · simp [zero]
    · have h:=(sq_le_sq.mpr ((err x zero).trans (le_abs_self L)))
      nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (ψ x))]
  have cost:=intervalIntegral.integral_mono (μ:=(volume:Measure ℝ)) cd ((((qc.pow 2).mul ((uc.sub pc).pow 2)).div_const 2).intervalIntegrable c d) (((qc.pow 2).mul continuous_const).intervalIntegrable c d) cmp
  change (∫ x in c..d,(ψ x)^2*(U x-profile x)^2/2)≤∫ x in c..d,(ψ x)^2*(L^2/2) at cost
  rw [intervalIntegral.integral_mul_const] at cost
  have mass:=separated_scale_receiver_clock_width (z:=z) rp cd (hLUnitBump:ℝ→ℝ) (show ContDiff ℝ 1 (hLUnitBump:ℝ→ℝ) from hLUnitBump.contDiff).continuous (fun _=>⟨hLUnitBump.nonneg,hLUnitBump.le_one⟩) off
  have mass' : (∫ x in c..d,(ψ x)^2)≤4*rad:=by simpa only [psi] using mass
  calc _ ≤ _ := cost
       _ ≤ 4*rad*(L^2/2):=mul_le_mul_of_nonneg_right mass' (by positivity)
       _ = _ := by dsimp only [L];ring

end KS.Stability
