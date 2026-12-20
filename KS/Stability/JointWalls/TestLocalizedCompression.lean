import KS.Stability.JointWalls.LocalizedCompression
import KS.Stability.JointWalls.PhysicalReceiverWindow
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The spatial charge uses the test's own mass on the true receiver and
background dissipation immediately to the right of that same mass. -/
theorem joint_wall_test_localized_compression {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {A : ℕ→ℝ} {n : ℕ} {d α : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ A n d α)
    {t η : ℝ} (v1 : 1≤A n) (ht : t∈Icc w.a w.b) (ep : 0<η)
    (collar : 4*(A n)/η≤4*(A n)^d*(A n)) (Y : ℝ→ℝ) (cy : Continuous Y) :
    let V:=A n
    let h:=4*V/η
    let l:=w.L t
    let z:=l+w.D t
    let U:=physicalKSHeightSlope φ hφ t
    let D:=fun x=>∫ u in x..x+h,(deriv (deriv U) u)^2
    (∫ x in l..z,deriv U x*(Y x)^2)/2≤η/2*(∫ x in l..z,(Y x)^2)+
      (8*V/η^2)*(∫ x in l..z,D x*(Y x)^2) := by
  intro V h l z U D
  have vp : 0<V:=zero_lt_one.trans_le v1
  have hp : 0<h:=div_pos (mul_pos (by norm_num) vp) ep
  have sm : ContDiff ℝ 2 U:=(physicalKSHeightSlope_space_contDiff_four φ hφ (w.start.trans_le ht.1)).of_le (by norm_num)
  let J:=fun u=>(deriv (deriv U) u)^2
  have cj : Continuous J:=sm.deriv'.continuous_deriv_one.pow 2
  let F:=fun x=>∫ u in (0:ℝ)..x,J u
  have cf : Continuous F:=intervalIntegral.continuous_primitive (fun a b=>cj.intervalIntegrable a b) 0
  have cd : Continuous D:=by
    apply ((cf.comp (continuous_id.add continuous_const)).sub cf).congr
    intro x
    change F (x+h)-F x=∫ u in x..x+h,J u
    have H:=intervalIntegral.integral_add_adjacent_intervals (cj.intervalIntegrable (μ:=volume) 0 x) (cj.intervalIntegrable x (x+h))
    dsimp only [F]
    linarith only [H]
  let p:=w.history (Fin.last n)
  have sup (x : ℝ) (hx : x∈Icc l z) : deriv U x≤η+(16*V/η^2)*D x:=by
    have loc:=w.space (Fin.last n) t ht x hx
    change |x-p.center t|≤3*p.width at loc
    have wide : 0≤p.width:=by linarith only [loc,abs_nonneg (x-p.center t)]
    apply joint_wall_localized_compression U (p:=p.layer.speed) sm vp ep
    intro s hs
    have tri:=abs_add_le (x-p.center t) (s-x)
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at tri
    have bound : |s-p.center t|≤4*p.width+4*V^d*V:=by
      rw [show s-p.center t=(x-p.center t)+(s-x) by ring]
      have sh : s≤x+h:=hs.2
      linarith only [tri,loc,wide,sh,collar]
    have foot:=p.foot t (w.time _ ht) s bound
    change |physicalKSHeightSlope φ hφ t s-p.layer.speed|≤A n
    simpa only [Fin.val_last,mul_zero,add_zero] using foot.2.2 0 (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
  let c:=16*V/η^2
  let f:=fun x=>(Y x)^2
  have fcont : Continuous f:=cy.pow 2
  have I:=intervalIntegral.integral_mono_on (μ:=volume) (show l≤z from le_add_of_nonneg_right (w.wide t ht).le)
    (((sm.continuous_deriv (by decide)).mul fcont).intervalIntegrable ..)
    (((continuous_const.mul fcont).add (continuous_const.mul (cd.mul fcont))).intervalIntegrable ..)
    (fun x hx=>show deriv U x*f x≤η*f x+c*(D x*f x) by
      have m:=mul_le_mul_of_nonneg_right (sup x hx) (sq_nonneg (Y x))
      change deriv U x*f x≤(η+c*D x)*f x at m
      linarith only [m])
  change (∫ x in l..z,deriv U x*f x)≤∫ x in l..z,η*f x+c*(D x*f x) at I
  rw [intervalIntegral.integral_add (f:=fun x=>η*f x) (g:=fun x=>c*(D x*f x)) ((continuous_const.mul fcont).intervalIntegrable ..)
    ((continuous_const.mul (cd.mul fcont)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at I
  change (∫ x in l..z,deriv U x*f x)/2≤η/2*(∫ x in l..z,f x)+(8*V/η^2)*(∫ x in l..z,D x*f x)
  dsimp only [c] at I
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply I.trans_eq
  ring
end KS.Stability