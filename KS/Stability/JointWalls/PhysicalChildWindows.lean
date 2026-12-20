import KS.Stability.JointWalls.ActualChildExit
import KS.Stability.JointWalls.WeightedSum
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Compose complete child windows and the single terminal fragment before
changing back to the inherited ancestor observation at the two ends. -/
theorem joint_wall_physical_child_windows {n : ℕ} {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (t : Fin (n+1) → ℝ) (b : ℝ)
    (A : Fin (n+1) → C(ℝ,ℝ)) (Ab : C(ℝ,ℝ)) (L D : ℝ → ℝ)
    (S : Fin n → WallOp) (R : WallOp) (V α d rate rough h : ℝ)
    (hp : 0<V) (hθ : j.θ=V^(-(2/3+α))) (age : j.age≤V^d) (cap : (j.L:ℝ)≤V)
    (ord : Monotone t) (terminal : t (Fin.last n)≤b) (hr : 0≤rate) :
    let extra := fun s => ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1 => j) s) (L s) (D s)
    let W := fun i => A i+extra (t i)
    let Z := Ab+extra b
    (∀ i,‖jointWallConjugatedFlow (W i.castSucc) (W i.succ) (S i)‖≤Real.exp (rate*(t i.succ-t i.castSucc))) →
    ‖jointWallConjugatedFlow (W (Fin.last n)) Z R‖≤Real.exp (rough*h) →
    ‖jointWallConjugatedFlow (A 0) Ab (R.comp (wallForwardNodes S (Fin.last n)))‖≤
      Real.exp (rate*(b-t 0)+V^(d+4/3-α)/4+rough*h) := by
  intro extra W Z full last
  let G := fun i : Fin n => jointWallConjugatedFlow (W i.castSucc) (W i.succ) (S i)
  let F := wallForwardNodes G
  let F₀ := wallForwardNodes S
  let r := jointWallConjugatedFlow (W (Fin.last n)) Z R
  have mid : ‖F (Fin.last n)‖≤Real.exp (rate*(t (Fin.last n)-t 0)) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    intro x
    let E := fun i => ‖F i x‖
    have leaf (i : Fin n) : E i.succ+0≤E i.castSucc*Real.exp (rate*(t i.succ-t i.castSucc)) := by
      change ‖G i (F i.castSucc x)‖+0≤_
      rw [add_zero,mul_comm (E i.castSucc)]
      exact ((G i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (full i) (norm_nonneg _))
    have sum := joint_wall_forward_sum t E (fun _ => 0) rate hr ord (fun _ => le_rfl) leaf
    simp only [Finset.sum_const_zero,add_zero] at sum
    change ‖F (Fin.last n) x‖≤‖x‖*Real.exp _ at sum
    simpa only [mul_comm (Real.exp _)] using sum
  have idn : jointWallConjugatedFlow (W 0) Z (R.comp (F₀ (Fin.last n)))=r.comp (F (Fin.last n)) := by
    apply ContinuousLinearMap.ext
    intro x
    change ancestorExp (-Z) (R (F₀ (Fin.last n) (ancestorExp (W 0) x)))=r (F (Fin.last n) x)
    change _=r (wallForwardNodes (fun i => jointWallConjugatedFlow (W i.castSucc) (W i.succ) (S i)) (Fin.last n) x)
    rw [joint_wall_conjugated_nodes]
    change _=ancestorExp (-Z) (R (ancestorExp (W (Fin.last n)) (ancestorExp (-(W (Fin.last n))) _)))
    rw [ancestor_exp_inverse]
    rfl
  have storage := joint_wall_actual_child_exit j (A 0) Ab (L (t 0)) (D (t 0)) (L b) (D b) (t 0) b V α d
    (R.comp (F₀ (Fin.last n))) hp hθ age cap
  change _≤Real.exp (V^(d+4/3-α)/4)*‖jointWallConjugatedFlow (W 0) Z (R.comp (F₀ (Fin.last n)))‖ at storage
  rw [idn] at storage
  have prod := (r.opNorm_comp_le _).trans (mul_le_mul last mid (norm_nonneg _) (Real.exp_pos _).le)
  apply (storage.trans (mul_le_mul_of_nonneg_left prod (Real.exp_pos _).le)).trans
  rw [←Real.exp_add,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left terminal hr]
end KS.Stability