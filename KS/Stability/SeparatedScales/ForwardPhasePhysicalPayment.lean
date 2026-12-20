import KS.Stability.SeparatedScales.ForwardPhaseWholeRank
import KS.Stability.SeparatedScales.ForwardPhaseRootData
import KS.Stability.Reverse.JointActualBackgroundRankPayment
open Set MeasureTheory Metric
namespace KS.Stability.ForwardPhase

def ForwardPhysicalRankPayment (Φ:ℝ→ℝ):Prop:=
    ∀ {φ:H1} {hφ} {t k ξ m A L:ℝ},0<t → 0<k → 0≤A → 0<L →
    ∀ ψ:ℝ→ℝ,ContDiff ℝ 2 ψ → HasCompactSupport ψ → (∀ x,0≤ψ x) →
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun Y x=>m+k^3*Φ (k*(x-Y))
    let P:=fun Y=>∫ x,ψ x^2*(U x-S Y x)^2
    let w:=fun y=>ψ (ξ+k⁻¹*y)
    let g:=fun x=>ψ x*(U x-S ξ x)
    let M:=(∫ x,|deriv Φ x|)+(∫ x,|x| *|deriv Φ x|)+(∫ x,|x|^2*|deriv Φ x|)
    (∀ Y,P ξ≤P Y) → (∀ y,|w y-w 0|≤L*|y|) → (∀ x,ψ x≠0 → |U x-S ξ x|≤A) →
    0.19*(∫ x,(deriv (deriv g) x)^2)≤(∫ x,(deriv (deriv g) x)^2)+
      (∫ x,deriv (S ξ) x*(g x)^2)/2+k^3/4*(A*L*M)^2

theorem qualified_physical_payment {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    (p0:shotFull 0 z 0 p=1) (p2:shotFull 0 z 2 p=0):
    ForwardPhysicalRankPayment (profile p):=by
  obtain ⟨cf,odd,cap,di,mass,mom,_,_⟩:=qualified_root_data hp p0 p2
  let Φ:=profile p
  intro φ hφ t k ξ m A L ht kp ap lp ψ cw ck pp U S P w g M min lip amp
  have I0:Integrable (fun x=>|deriv Φ x|):=by simpa using mom 0 (by decide)
  have I1:Integrable (fun x=>|x| *|deriv Φ x|):=by simpa using mom 1 (by decide)
  apply reverse_joint_actual_background_rank_payment (φ:=φ) (hφ:=hφ) (ξ:=ξ) (m:=m)
    ht kp ap lp (by norm_num : (0:ℝ)≤100) Φ ψ (cf.of_le (by decide)) cw.continuous ck pp cap I0 I1 (mom 2 (by decide)) min lip amp
  let loc:=fun y:ℝ=>ξ+k⁻¹*y
  have reg:ContDiff ℝ 2 U:=(physicalKSHeightSlope_space_contDiff_four φ hφ ht).of_le (by decide)
  have gC:ContDiff ℝ 2 g:=by
    apply cw.mul;apply reg.sub;apply contDiff_const.add;apply contDiff_const.mul;apply cf.comp
    exact contDiff_const.mul (contDiff_id.sub contDiff_const)
  have gK:HasCompactSupport g:=ck.mul_right
  have fK:HasCompactSupport (g ∘ loc):=(gK.comp_homeomorph (Homeomorph.addLeft ξ)).comp_homeomorph (Homeomorph.mulLeft₀ k⁻¹ (inv_ne_zero kp.ne'))
  exact whole_rank hp cf odd di mass (g ∘ loc) (gC.comp (contDiff_const.add (contDiff_const.mul contDiff_id))) fK
theorem actual_physical_rank_payment :
    ∃ p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ),let Φ:=profile p
    Φ 0=0 ∧ (∑' n,shockSpatialLayer 0 z (shotArg p) 2 n 0).re=0 ∧
    ∀ {φ:H1} {hφ} {t k ξ m A L:ℝ},0<t → 0<k → 0≤A → 0<L →
    ∀ ψ:ℝ→ℝ,ContDiff ℝ 2 ψ → HasCompactSupport ψ → (∀ x,0≤ψ x) →
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun Y x=>m+k^3*Φ (k*(x-Y))
    let P:=fun Y=>∫ x,ψ x^2*(U x-S Y x)^2
    let w:=fun y=>ψ (ξ+k⁻¹*y)
    let g:=fun x=>ψ x*(U x-S ξ x)
    let M:=(∫ x,|deriv Φ x|)+(∫ x,|x| *|deriv Φ x|)+(∫ x,|x|^2*|deriv Φ x|)
    (∀ Y,P ξ≤P Y) → (∀ y,|w y-w 0|≤L*|y|) → (∀ x,ψ x≠0 → |U x-S ξ x|≤A) →
    0.19*(∫ x,(deriv (deriv g) x)^2)≤(∫ x,(deriv (deriv g) x)^2)+
      (∫ x,deriv (S ξ) x*(g x)^2)/2+k^3/4*(A*L*M)^2:=by
  obtain ⟨r,rl,ru,rt,p,hp,p0,p2⟩:=ShotIntegerCertificate.actual_shooting_root (ε:=0) (by norm_num) (by norm_num)
  rw [pure_rate rl rt] at p0 p2
  simp only [one_pow,mul_one,mul_zero,add_zero] at p0 p2
  obtain ⟨_,_,_,_,_,_,h0,h2⟩:=qualified_root_data hp p0 p2
  exact ⟨p,hp,h0,h2,qualified_physical_payment hp p0 p2⟩
end KS.Stability.ForwardPhase
