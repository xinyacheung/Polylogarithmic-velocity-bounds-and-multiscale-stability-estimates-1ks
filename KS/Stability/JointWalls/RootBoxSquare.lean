import KS.Stability.JointWalls.RootBoxEndpoint
import Mathlib.MeasureTheory.Integral.Prod
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Pull a spacetime forcing into the static unit cell in reverse time.
The spatial Jacobian is kept until the final physical endpoint pairing. -/
theorem joint_wall_root_box_square (H : ℝ≥0) (a l d : ℝ) (hd : 0<d)
    (E : ℝ × ℝ → ℝ) (Q : C(TimeInterval H,CellL2))
    (hE : Integrable (fun p=>(E p)^2) ((volume.restrict (Ioc a (a+H.val))).prod volume))
    (rep : ∀ r : TimeInterval H,(Q r : ℝ → ℝ) =ᵐ[cellMeasure] fun y=>E (a+H.val-r.val,l+d*y)) :
    d*(∫ r in (0:ℝ)..H.val,‖Q (projIcc 0 H.val H.property r)‖^2)≤
      ∫ p,(E p)^2 ∂((volume.restrict (Ioc a (a+H.val))).prod volume) := by
  let θ := projIcc 0 H.val H.property
  let V := fun t : ℝ => d*‖Q (θ (a+H.val-t))‖^2
  have slice (r : TimeInterval H) : d*‖Q r‖^2 =
      ∫ b in l..(l+d),(E (a+H.val-r.val,b))^2 :=
    joint_wall_root_box_norm l d hd (fun y=>E (a+H.val-r.val,y)) (Q r) (rep r)
  have cv : Continuous V := by
    have c : Continuous (fun t : ℝ => θ (a+H.val-t)) := continuous_projIcc.comp (continuous_const.sub continuous_id)
    exact continuous_const.mul ((Q.continuous.comp c).norm.pow 2)
  have changeT : d*(∫ r in (0:ℝ)..H.val,‖Q (θ r)‖^2)=∫ t in a..(a+H.val),V t := by
    rw [←intervalIntegral.integral_const_mul]
    have Hc := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=H.val) V (a+H.val)
    rw [add_sub_cancel_right,sub_zero] at Hc
    apply Eq.trans _ Hc
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [V]
    rw [sub_sub_cancel]
  rw [changeT,intervalIntegral.integral_of_le (le_add_of_nonneg_right H.property),integral_prod _ hE]
  apply integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_add_of_nonneg_right H.property)).mp (cv.intervalIntegrable ..)) hE.integral_prod_left
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=a+H.val)),hE.prod_right_ae] with t ht he
  have span : a+H.val-t≤H.val := by
    apply sub_le_iff_le_add.mpr
    calc a+H.val ≤ t+H.val := by gcongr; exact ht.1.le
         _ = H.val+t := add_comm _ _
  let r : TimeInterval H := ⟨a+H.val-t,sub_nonneg.mpr ht.2,span⟩
  have idr : θ (a+H.val-t)=r := projIcc_of_mem H.property r.property
  have back : a+H.val-r.val=t := by dsimp [r];ring
  change d*‖Q (θ (a+H.val-t))‖^2≤_
  rw [idr,slice,back,intervalIntegral.integral_of_le (le_add_of_nonneg_right hd.le)]
  exact setIntegral_le_integral he (Eventually.of_forall (fun _=>sq_nonneg _))
end KS.Stability
