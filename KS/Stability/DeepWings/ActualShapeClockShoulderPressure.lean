import KS.Stability.Reverse.JointActualFlatSlope
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative

open Set Filter MeasureTheory SchwartzMap
open scoped Topology

namespace KS.Stability

/-- In the interior of a genuine isolated cutoff plateau, small relative
curvature bounds the physical velocity slope without using the distance
from the minimizing phase. The permitted starting point can be anywhere
in the plateau with one one-sided buffer of length V^(-1/3+σ). -/
theorem actual_deep_wing_shape_clock_shoulder_pressure
    {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {t V σ a k ξ m c d x B C γ : ℝ}
    (tp : 0<t) (V1 : 1≤V) (σp : 0≤σ) (a0 : 0<a) (aV : a≤V) (kp : 0<k)
    (k₃ : k^3=a) (Bp : 0≤B) (Cp : 0≤C) (γp : 0<γ)
    (Φ ψ : ℝ→ℝ) (cΦ : ContDiff ℝ 2 Φ) (cψ : ContDiff ℝ 2 ψ)
    (tail : ∀ y,|deriv Φ y|≤C*Real.exp (-γ*|y|)) :
    let ℓ := V^(-1/3+σ)
    let U := physicalKSHeightSlope φ hφ t
    let S := fun y => m+a*Φ (k*(y-ξ))
    let R := U-S
    (∀ y∈Icc x (x+ℓ), |R y|≤B*V) →
    (∀ y∈Ioo x (x+ℓ), ψ y=1) →
    c≤x → x+ℓ≤d →
    (∫ y in c..d,(deriv (deriv (ψ*R)) y)^2)≤a^3*V^(-30*σ) →
    (σ/γ)*Real.log V≤|k*(x-ξ)| →
    |deriv U x|≤(3*B+2+C)*V^(4/3-σ) := by
  intro ℓ U S R cap flat cx xd cost wing
  have Vp := zero_lt_one.trans_le V1
  have lp : 0<ℓ := Real.rpow_pos_of_pos Vp _
  have xl : x<x+ℓ := lt_add_of_pos_right _ lp
  have cU : ContDiff ℝ 2 U := (physicalKSHeightSlope_space_contDiff_four φ hφ tp).of_le (by norm_num)
  have inner : ContDiff ℝ 2 (fun y : ℝ => k*(y-ξ)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have cS : ContDiff ℝ 2 S := contDiff_const.add (contDiff_const.mul (cΦ.comp inner))
  have cR : ContDiff ℝ 2 R := cU.sub cS
  have j2 : Continuous (deriv (deriv (ψ*R))) := (show ContDiff ℝ 0 _ from (cψ.mul cR).deriv'.deriv').continuous
  have eq : (∫ y in x..x+ℓ,(deriv (deriv R) y)^2)=∫ y in x..x+ℓ,(deriv (deriv (ψ*R)) y)^2 := by
    rw [intervalIntegral.integral_of_le xl.le,intervalIntegral.integral_of_le xl.le,
      ←Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=x) (b:=x+ℓ))] with y hy
    have interior : ∀ᶠ z in 𝓝 y,z∈Ioo x (x+ℓ) := Ioo_mem_nhds hy.1 hy.2
    have same : R=ᶠ[𝓝 y] ψ*R := interior.mono fun z hz => by
      change R z=ψ z*R z
      rw [flat z hz,one_mul]
    rw [same.deriv.deriv_eq]
  have loc : (∫ y in x..x+ℓ,(deriv (deriv R) y)^2)≤a^3*V^(-30*σ) :=
    (le_of_eq eq).trans ((intervalIntegral.integral_mono_interval (μ:=volume) cx xl.le xd
      (Eventually.of_forall (fun _=>sq_nonneg _)) ((j2.pow 2).intervalIntegrable c d)).trans cost)
  have slope := reverse_joint_actual_flat_slope R cR xl
    (cap x ⟨le_rfl,xl.le⟩) (cap (x+ℓ) ⟨xl.le,le_rfl⟩) x ⟨le_rfl,xl.le⟩
  rw [add_sub_cancel_left] at slope
  let F := V^(4/3-σ)
  have Fp : 0<F := Real.rpow_pos_of_pos Vp _
  have q : B*V/ℓ=B*F := by
    rw [mul_div_assoc]
    congr 1
    dsimp only [ℓ,F]
    rw [div_eq_mul_inv,←Real.rpow_neg Vp.le]
    calc
      V*V^(-(-1/3+σ))=V^(1:ℝ)*V^(-(-1/3+σ)) := by rw [Real.rpow_one]
      _ = V^(4/3-σ) := by rw [←Real.rpow_add Vp]; congr 1; ring
  have ar : a^3≤V^3 := pow_le_pow_left₀ a0.le aV 3
  have curv : ℓ*(a^3*V^(-30*σ))≤F^2 := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ar (Real.rpow_nonneg Vp.le _)) lp.le).trans
    dsimp only [ℓ,F]
    rw [←Real.rpow_natCast V 3,←Real.rpow_add Vp,←Real.rpow_add Vp,←Real.rpow_natCast _ 2,←Real.rpow_mul Vp.le]
    apply Real.rpow_le_rpow_of_exponent_le V1
    norm_num
    linarith
  have paid := mul_le_mul_of_nonneg_left loc (show 0≤2*ℓ by positivity)
  have rcap : |deriv R x|≤(3*B+2)*F := by
    rw [q] at slope
    apply (sq_le_sq.mp ?_).trans_eq (abs_of_nonneg (by positivity))
    nlinarith only [slope,paid,curv,sq_nonneg (B*F),sq_nonneg F,
      mul_nonneg (mul_nonneg Bp Fp.le) Fp.le]
  have ak : a*k≤V^(4/3:ℝ) := by
    have p : k≤V^(1/3:ℝ) := by
      apply (pow_le_pow_iff_left₀ kp.le (Real.rpow_nonneg Vp.le _) (by decide : (3:ℕ)≠0)).mp
      rw [k₃,←Real.rpow_natCast _ 3,←Real.rpow_mul Vp.le]
      norm_num
      exact aV
    calc
      a*k≤V*V^(1/3:ℝ) := mul_le_mul aV p kp.le Vp.le
      _ = V^(1:ℝ)*V^(1/3:ℝ) := by rw [Real.rpow_one]
      _ = V^(4/3:ℝ) := by rw [←Real.rpow_add Vp]; norm_num
  have decay : Real.exp (-γ*|k*(x-ξ)|)≤V^(-σ) := by
    rw [Real.rpow_def_of_pos Vp]
    apply Real.exp_le_exp.mpr
    have pay := mul_le_mul_of_nonneg_left wing γp.le
    rw [←mul_assoc,show γ*(σ/γ)=σ by field_simp] at pay
    linarith only [pay]
  have ds : deriv S x=a*k*deriv Φ (k*(x-ξ)) := by
    have hk := ((hasDerivAt_id x).sub_const ξ).const_mul k
    have ff := (cΦ.differentiable (by decide) (k*(x-ξ))).hasDerivAt.comp x hk
    have gg := (ff.const_mul a).const_add m
    change HasDerivAt S _ x at gg
    rw [gg.deriv]
    ring
  have sc : |deriv S x|≤C*F := by
    rw [ds,abs_mul,abs_of_nonneg (mul_nonneg a0.le kp.le)]
    calc
      _ ≤ (a*k)*(C*V^(-σ)) := mul_le_mul_of_nonneg_left
        ((tail _).trans (mul_le_mul_of_nonneg_left decay Cp)) (mul_nonneg a0.le kp.le)
      _ ≤ V^(4/3:ℝ)*(C*V^(-σ)) := mul_le_mul_of_nonneg_right ak (by positivity)
      _ = C*F := by
        rw [←mul_left_comm,←Real.rpow_add Vp]
        rfl
  have R' : deriv R x=deriv U x-deriv S x :=
    (((cU.differentiable (by decide) x).hasDerivAt).fun_sub ((cS.differentiable (by decide) x).hasDerivAt)).deriv
  change |deriv U x|≤(3*B+2+C)*F
  calc
    |deriv U x| = |deriv R x+deriv S x| := by rw [R',sub_add_cancel]
    _ ≤ |deriv R x|+|deriv S x| := abs_add_le _ _
    _ ≤ (3*B+2)*F+C*F := add_le_add rcap sc
    _ = _ := by ring

end KS.Stability
