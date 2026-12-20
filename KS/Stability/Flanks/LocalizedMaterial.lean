import KS.Stability.Reverse.JointCanonicalPartitionSlice
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem macro_flank_localized_material {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (R : ℝ) (rp : 0<R) {K t : ℝ} (kp : 0<K) (ht : 0<t)
    (F Y : ℝ→ℝ) (cy : Continuous Y) (compact : HasCompactSupport Y) (H : ℝ) :
    let q:=physicalTwoFlankWeight φ hφ R rp K (31/25) (5/4)
    let U:=physicalKSHeightSlope φ hφ t
    let m:=fun x=>(deriv (fun s=>q s x) t+U x*deriv (q t) x)/(2*q t x)
    Integrable (fun x=>(F x+m x)*(Y x)^2) →
    (∀ᵐ x ∂volume,Y x≠0 → |deriv U x/2+m x|≤H) →
    (∫ x,(F x+m x)*(Y x)^2)≤(∫ x,F x*(Y x)^2)-(∫ x,deriv U x*(Y x)^2)/2+H*(∫ x,(Y x)^2) := by
  intro q U m If bound
  have pos (x : ℝ) : 0<q t x:=by
    have H:=physicalTwoFlankWeight_bounds φ hφ R rp K (by norm_num : (0:ℝ)≤31/25) (by norm_num : (31/25:ℝ)<5/4) (by norm_num) t x
    exact H.1.trans_le H.2.1
  have cw : ContDiff ℝ 2 (q t):=(physicalTwoFlankWeight_space_contDiff_four φ hφ R rp kp (31/25) (5/4) ht).of_le (by decide)
  have ct : Continuous (fun x=>deriv (fun s=>q s x) t):=by
    refine continuous_iff_continuousAt.mpr fun x=>?_
    have h:=(physicalTwoFlankWeight_joint_time_field φ hφ R rp kp (31/25) (5/4) ht (le_refl t) (show x-1≤x+1 by linarith)).2
    have hm : MapsTo (fun z : ℝ=>(t,z)) (Icc (x-1) (x+1)) (Icc t t ×ˢ Icc (x-1) (x+1)):=fun _ hz=>⟨⟨le_rfl,le_rfl⟩,hz⟩
    exact (h.comp (continuous_const.prodMk continuous_id).continuousOn hm).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have cu : ContDiff ℝ 4 U:=physicalKSHeightSlope_space_contDiff_four φ hφ ht
  have cm : Continuous m:=(ct.add (cu.continuous.mul (cw.continuous_deriv (by decide)))).div
    (continuous_const.mul cw.continuous) (fun x=>mul_ne_zero (by norm_num : (2:ℝ)≠0) (pos x).ne')
  let u:=fun x=>deriv U x*(Y x)^2
  let v:=fun x=>m x*(Y x)^2
  have cq : HasCompactSupport (fun x=>(Y x)^2):=by simp only [pow_two];exact compact.mul_left
  have imu : Integrable u:=((cu.continuous_deriv (by decide)).mul (cy.pow 2)).integrable_of_hasCompactSupport cq.mul_left
  have imv : Integrable v:=(cm.mul (cy.pow 2)).integrable_of_hasCompactSupport cq.mul_left
  have iF : Integrable (fun x=>F x*(Y x)^2):=(If.sub imv).congr (.of_forall (fun x=>by change (F x+m x)*(Y x)^2-m x*(Y x)^2=_;ring))
  have mass : Integrable (fun x=>(Y x)^2):=(cy.pow 2).integrable_of_hasCompactSupport cq
  have price:=integral_mono_ae ((imu.div_const 2).add imv) (mass.const_mul H) (by
    filter_upwards [bound] with x hx
    change u x/2+v x≤H*(Y x)^2
    dsimp only [u,v]
    by_cases nz : Y x=0
    · simp [nz]
    · linarith only [mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hx nz)) (sq_nonneg (Y x))])
  change (∫ x,u x/2+v x)≤∫ x,H*(Y x)^2 at price
  rw [integral_add (imu.div_const 2) imv,integral_div,integral_const_mul] at price
  simp_rw [add_mul (F _) (m _) _]
  rw [integral_add iF imv]
  change _≤(∫ x,F x*(Y x)^2)-(∫ x,u x)/2+H*(∫ x,(Y x)^2)
  linarith only [price]
end KS.Stability

