import KS.Stability.JointWalls.WeightedFarPair
import KS.Stability.PhysicalSpace.ActualFiniteAncestorWeight
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform in both the clipped time and space coordinates, from the actual
layer's own height Lipschitz bound and its two-foot envelope. -/
theorem joint_wall_real_storage {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ)
    (ht : 0≤j.θ) (t x : ℝ) :
    0≤j.observe 0 0 x t ∧ j.observe 0 0 x t≤j.θ*j.age*(j.L:ℝ)^2/4 := by
  let G := fun z => physicalKSGalileanHeight φ hφ j.speed j.epoch (projIcc j.a j.b j.hab t) (projIcc j.u j.v j.huv z)
  have Lip := clipped_height_lipschitz j.huv j.L.coe_nonneg (j.spaceLip _ (projIcc j.a j.b j.hab t).property)
  have gap := twoFootEnvelope_gap_bound j.hAge Lip (x+0*(t-0)-j.speed*(t-j.epoch))
  change 0≤j.θ/2*(G _-twoFootEnvelope G j.age _) ∧ j.θ/2*(G _-twoFootEnvelope G j.age _)≤_
  refine ⟨mul_nonneg (div_nonneg ht (by norm_num)) gap.1,?_⟩
  apply (mul_le_mul_of_nonneg_left gap.2 (div_nonneg ht (by norm_num))).trans_eq
  ring

theorem joint_wall_child_storage_scale {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ)
    (V α D : ℝ) (vpos : 0<V) (hθ : j.θ=V^(-(2/3+α))) (age : j.age≤V^D) (speed : (j.L:ℝ)≤V)
    (t x : ℝ) : 0≤j.observe 0 0 x t ∧ j.observe 0 0 x t≤V^(D+4/3-α)/4 := by
  have wt : 0≤j.θ := hθ ▸ Real.rpow_nonneg vpos.le _
  have bound := joint_wall_real_storage j wt t x
  refine ⟨bound.1,bound.2.trans ?_⟩
  rw [hθ]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left age (Real.rpow_nonneg vpos.le _))
    (pow_le_pow_left₀ j.L.coe_nonneg speed 2) (sq_nonneg _) (by positivity)).trans_eq
  rw [←Real.rpow_natCast V 2,←Real.rpow_add vpos,←Real.rpow_add vpos]
  congr 1
  norm_num
  ring

theorem joint_wall_added_layer_once (Ba Bb C₀ C₁ : C(ℝ,ℝ)) (S : WallOp) (Ω : ℝ)
    (start : ∀ y∈Icc (0:ℝ) 1,0≤C₀ y) (finish : ∀ y∈Icc (0:ℝ) 1,C₁ y≤Ω) :
    ‖jointWallConjugatedFlow Ba Bb S‖≤Real.exp Ω*‖jointWallConjugatedFlow (Ba+C₀) (Bb+C₁) S‖ := by
  let V := jointWallConjugatedFlow (Ba+C₀) (Bb+C₁) S
  have op (A : C(ℝ,ℝ)) (c : ℝ) (h : ∀ y∈Icc (0:ℝ) 1,A y≤c) (p : CellL2) :
      ‖ancestorExp A p‖≤Real.exp c*‖p‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [cell_mulC_ae (ancestorExpC A) p,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with y H hy
    change (ancestorExp A p) y=Real.exp (A y)*p y at H
    rw [H,norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h y (mem_Icc_of_Ioc hy))) (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  intro p
  have inp := op (-C₀) 0 (fun y hy => neg_nonpos.mpr (start y hy)) p
  rw [Real.exp_zero,one_mul] at inp
  have out := op C₁ Ω finish (V (ancestorExp (-C₀) p))
  change ‖ancestorExp C₁ (ancestorExp (-(Bb+C₁)) (S (ancestorExp (Ba+C₀) (ancestorExp (-C₀) p))))‖≤_ at out
  rw [joint_wall_ancestor_exp_add,joint_wall_ancestor_exp_add,
    show -(Bb+C₁)+C₁= -Bb by abel,show -C₀+(Ba+C₀)=Ba by abel] at out
  apply out.trans
  have H := (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left inp (norm_nonneg V))
  exact (mul_le_mul_of_nonneg_left H (Real.exp_pos _).le).trans_eq (by ring)
end KS.Stability