import KS.Stability.Flanks.ShapeCutoffMass
import KS.Stability.Reverse.JointLocalMacroDeepPhase
import KS.Stability.Reverse.JointTrueShockPhaseBudget
import KS.Stability.Ritz.ModeLedgerFrozenReference
open Set MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Select the single moving bump once. Registration of the actual coarse flanks
then gives existence and localization of every minimizer for this very bump and
the frozen spectrum wave. The constants precede the solution and the observation. -/
theorem separated_scale_receiver_frozen_minimizer :
    ∃ (η : ℝ→ℝ) (J : ℝ),η=(hLUnitBump:ℝ→ℝ) ∧ 0≤J ∧ ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ x,η x∈Icc (0:ℝ) 1) ∧
    (∀ x,|x|≤1 → η x=1) ∧ (∀ x,2< |x| → η x=0) ∧
    ∀ {Φ Ct} (_F : RitzModeLedger.FrozenReference Φ Ct)
    {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {t z rad : ℝ} (rp : 0<rad),
    localizedPhysicalFlankFit φ hφ t z rad rp 7 J 36 →
    let m:=physicalTwoFlankCenter φ hφ rad rp t z
    let a:=physicalTwoFlankHalfJump φ hφ rad rp t z
    let k:=a^(1/3:ℝ)
    let ψ:=fun x=>η ((x-z)/rad)
    let Q:=fun Y=>∫ x,(ψ x)^2*(physicalKSHeightSlope φ hφ t x-m-a*Φ (k*(x-Y)))^2
    (∃ ξ,∀ y,Q ξ≤Q y) ∧ ∀ ξ,(∀ y,Q ξ≤Q y) → |ξ-z|≤rad/2 := by
  let b : ContDiffBump (0:ℝ):=⟨1,2,by norm_num,by norm_num⟩
  let f:=fun x : ℝ=>(b x)^2
  let J:=∫ x,|deriv f x|
  have flat (x:ℝ) (hx:|x|≤1):b x=1:=b.one_of_mem_closedBall (x:=x) (by simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hx)
  have out (x:ℝ) (hx:2< |x|):b x=0:=b.zero_of_le_dist (by change 2≤dist x 0;simpa only [Real.dist_eq,sub_zero] using hx.le)
  refine ⟨b,J,rfl,integral_nonneg (fun _=>abs_nonneg _),b.contDiff,fun _=>⟨b.nonneg,b.le_one⟩,flat,out,?_⟩
  intro Φ Ct F φ hφ t z rad rp fit m a k ψ Q
  let χ:=fun x=>(ψ x)^2
  have sm : ContDiff ℝ 1 χ:=(b.contDiff.comp ((contDiff_id.sub contDiff_const).div_const rad)).pow 2
  have mid (x:ℝ) (hx:|x-z|≤rad) : χ x=1:=by
    have H:=flat ((x-z)/rad) (by rw [abs_div,abs_of_pos rp,div_le_one rp];exact hx)
    dsimp only [χ,ψ];rw [H];norm_num
  have outside (x:ℝ) (hx:2*rad< |x-z|) : χ x=0:=by
    have H:=out ((x-z)/rad) (by rw [abs_div,abs_of_pos rp,lt_div_iff₀ rp];exact hx)
    simp only [χ,ψ,H,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  have hc : HasCompactSupport χ:=exists_compact_iff_hasCompactSupport.mp ⟨Icc (z-2*rad) (z+2*rad),isCompact_Icc,
    fun x hx=>outside x (lt_of_not_ge (fun e=>hx ⟨by linarith only [(abs_le.mp e).1],by linarith only [(abs_le.mp e).2]⟩))⟩
  have norm (x:ℝ) : |deriv χ x|=rad⁻¹*|deriv f (rad⁻¹*(x-z))|:=by
    have base := (((b.contDiff : ContDiff ℝ 1 (b:ℝ→ℝ)).pow 2).differentiable (by decide) (rad⁻¹*(x-z))).hasDerivAt
    change HasDerivAt f (deriv f (rad⁻¹*(x-z))) _ at base
    have d := base.comp x (((hasDerivAt_id x).sub_const z).const_mul rad⁻¹)
    have id : χ=fun x=>f (rad⁻¹*(x-z)):=by funext x;dsimp only [χ,f,ψ];rw [div_eq_inv_mul]
    change HasDerivAt (fun x=>f (rad⁻¹*(x-z))) _ x at d
    rw [id,d.deriv,mul_one,abs_mul,abs_of_pos (inv_pos.mpr rp),mul_comm]
  have variation : (∫ x,|deriv χ x|)≤J:=by
    simp_rw [norm]
    rw [integral_const_mul,integral_sub_right_eq_self (fun x : ℝ=>|deriv f (rad⁻¹*x)|) z (μ:=volume),
      Measure.integral_comp_mul_left (fun x : ℝ=>|deriv f x|),inv_inv,abs_of_pos rp,smul_eq_mul]
    change rad⁻¹*(rad*J)≤J;field_simp; rfl
  have zero : Φ 0=0:=by have z:=F.odd 0;rw [neg_zero] at z;linarith
  obtain ⟨amp,inte,mom⟩:=reverse_joint_shock_phase_budget Φ F.regular.continuous zero F.far
  obtain ⟨ex,where'⟩:=fit Φ χ F.regular.continuous sm hc (fun _=>⟨sq_nonneg _,pow_le_one₀ b.nonneg b.le_one⟩) mid outside amp inte mom variation
  exact ⟨ex,fun ξ min=>where' ξ (min z)⟩

end KS.Stability


