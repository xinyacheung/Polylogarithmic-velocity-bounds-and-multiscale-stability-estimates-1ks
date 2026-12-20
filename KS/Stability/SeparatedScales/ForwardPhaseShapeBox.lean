import KS.Stability.SeparatedScales.ForwardPhaseBoxPayment
import KS.Stability.SeparatedScales.ForwardPhaseRankScale
open Set MeasureTheory Metric Filter
namespace KS.Stability.ForwardPhase

def PhysicalShapeBox (Φ:ℝ→ℝ) (C:ℝ):Prop:=
    ∀ {V k Z mark c d t ξ m κ δ:ℝ},1≤V → 0<k → k^3≤V → 0≤Z → 0<t → κ+δ≤0.19 →
    ∀ {φ:H1} {hφ},let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let rad:=h*V*V^(1/12000:ℝ)
    let ψ:=macroFlankShapeCutoff rad mark
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun q x=>m+k^3*Φ (k*(x-q))
    let g:=fun x=>ψ x*(U x-S ξ x)
    let G:=fun q=>∫ x in c..d,ψ x^2*(U x-S q x)^2/2
    let rank:=(((3+Z)*C*rankMoment Φ)^2/4)*rad*V^(2-2/24000:ℝ)
    c≤mark-2*rad → mark+2*rad≤d → sInf (range G)=G ξ →
    (∀ x∈Icc c d,ψ x≠0 → |U x-S ξ x|≤(3+Z)*V) →
    (κ+δ)*(∫ x in c..d,(iteratedDeriv 2 g x)^2)≤
      (∫ x in c..d,(iteratedDeriv 2 g x)^2+deriv (S ξ) x*g x^2/2)+rank

theorem physical_shape_box_at_root {Φ:ℝ→ℝ} (payment:ForwardPhysicalRankPayment Φ) (cf:ContDiff ℝ 2 Φ):
    ∃ C:ℝ,0<C ∧ PhysicalShapeBox Φ C:=by
  obtain ⟨B,bp,shape⟩:=macro_flank_shape_cutoff
  let C:=1+B 1
  have cp:0<C:=by dsimp only [C];linarith [bp 1]
  refine ⟨C,cp,?_⟩;intro V k Z mark c d t ξ m κ δ v1 kp ku zp tp reserve φ hφ h rad ψ U S g G rank left right min amp
  obtain ⟨hp,rp,wide⟩:=scheduled_rad_power v1
  change 0<rad at rp
  have vp:=zero_lt_one.trans_le v1
  let L:=C/(k*rad)
  have lp:0<L:=by dsimp only [L];positivity
  have cd:c≤d:=by linarith
  obtain ⟨smooth,compact,range,flat,off,jet,_,_⟩:=shape (rad:=rad) (h:=rad/40) (V:=1) rp (by positivity) (by norm_num) (by linarith) mark
  have cw:ContDiff ℝ 2 ψ:=smooth.of_le (by norm_num)
  have supp:tsupport ψ⊆Icc c d:=by
    apply closure_minimal _ isClosed_Icc;intro x hx
    by_contra hn
    have neq:ψ x≠0:=hx
    apply neq;apply off
    by_contra q;have J:=abs_lt.mp (lt_of_not_ge q)
    exact hn ⟨by linarith [J.1],by linarith [J.2]⟩
  have der (x:ℝ):‖deriv ψ x‖≤C/rad:=by
    have J:=jet 1 x
    change |iteratedDeriv 1 ψ x|≤B 1*(rad⁻¹)^1 at J
    simp only [iteratedDeriv_one,pow_one] at J
    rw [Real.norm_eq_abs,div_eq_mul_inv]
    exact J.trans (mul_le_mul_of_nonneg_right (by dsimp only [C];linarith) (inv_nonneg.mpr rp.le))
  have lip (y:ℝ):|ψ (ξ+k⁻¹*y)-ψ ξ|≤L*|y|:=by
    have J:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=ψ) (fun u (_:u∈(univ:Set ℝ))=>cw.differentiable (by decide) u)
      (fun u _=>der u) (convex_univ:Convex ℝ (univ:Set ℝ)) (mem_univ ξ) (mem_univ (ξ+k⁻¹*y))
    simp only [Real.norm_eq_abs,add_sub_cancel_left,abs_mul,abs_of_pos (inv_pos.mpr kp)] at J
    apply J.trans_eq;dsimp only [L];ring
  have cap:0≤(3+Z)*V:=by positivity
  have P:=boxed_payment payment cf (φ:=φ) (hφ:=hφ) (ξ:=ξ) (m:=m) tp kp cd cap lp ψ cw compact (fun x=>(range x).1) supp min lip amp
  have price:=scheduled_rank_rate (C:=C) (Z:=Z) (M:=rankMoment Φ) v1 kp rp ku wide
  have pos:0≤∫ x in c..d,(iteratedDeriv 2 g x)^2:=intervalIntegral.integral_nonneg cd (fun _ _=>sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right reserve pos).trans (P.trans (add_le_add le_rfl price))
end KS.Stability.ForwardPhase
