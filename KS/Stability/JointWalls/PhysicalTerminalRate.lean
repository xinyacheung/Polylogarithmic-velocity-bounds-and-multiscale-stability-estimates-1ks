import KS.Stability.JointWalls.WeightedTubeEndpoint
import KS.Stability.JointWalls.WeightedEndpoints
import KS.Stability.JointWalls.WeightedSum
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Terminal clamped operator in its inherited physical ancestor. The
positive forward dissipation is the same one used on shallow child cells. -/
theorem joint_wall_physical_terminal_rate {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {n : ℕ}
    (t : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0) (M : ℝ)
    (U : (i : Fin n) → CanonicalWallCell φ hφ (t i.castSucc) (T i) M)
    (L D : ℝ → ℝ) (Anc : ℝ → C(ℝ,ℝ)) (k m Γ P : ℝ)
    (ord : Monotone t) (hk : 0≤k) (cap : k^3≤2*m) (gpos : 0≤Γ) (pref : 0≤P) :
    let A := fun i => ancestorPhysical (Anc (t i)) (L (t i)) (D (t i))
    let S := wallForwardNodes (fun i => (U i).S)
    let e := Fin.last n
    (∀ x : CellL2,let y := fun i => S i (ancestorExp (A 0) x)
      let E := fun i => ‖ancestorExp (-(A i)) (y i)‖^2
      ∀ i : Fin n,let leaf := jointCanonicalLeaf (U i) (U i) (y i.castSucc) 0
        E i.succ+(∫ r,(leaf.weightedChild Anc r)^2 ∂timeMeasure (T i))/P≤E i.castSucc*Real.exp (Γ*k^4*(t i.succ-t i.castSucc))) →
    ‖jointWallConjugatedFlow (A 0) (A e) (S e)‖≤Real.exp (Γ*(2*m)^(4/3:ℝ)/2*(t e-t 0)) := by
  intro A S e reserve
  have cmp : k^4≤(2*m)^(4/3:ℝ) := by
    have H := Real.rpow_le_rpow (show 0≤k^3 by positivity) cap (show 0≤(4/3:ℝ) by norm_num)
    rw [←Real.rpow_natCast k 3,←Real.rpow_mul hk] at H
    norm_num at H
    exact H
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro x
  let y := fun i => S i (ancestorExp (A 0) x)
  let E := fun i => ‖ancestorExp (-(A i)) (y i)‖^2
  have ini : E 0=‖x‖^2 := by
    change ‖ancestorExp (-(A 0)) (ancestorExp (A 0) x)‖^2=_
    rw [show ancestorExp (-(A 0)) (ancestorExp (A 0) x)=x by simpa only [neg_neg] using ancestor_exp_inverse (-(A 0)) x]
  have step (i : Fin n) : E i.succ+0≤E i.castSucc*Real.exp (Γ*k^4*(t i.succ-t i.castSucc)) := by
    have H := reserve x i
    exact (add_le_add_right (div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) pref) _).trans H
  have H := joint_wall_forward_sum t E (fun _ => 0) (Γ*k^4) (mul_nonneg gpos (by positivity)) ord (fun _ => le_rfl) step
  simp only [Finset.sum_const_zero,add_zero,ini] at H
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp
  have time := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cmp gpos) (sub_nonneg.mpr (ord (Fin.zero_le e)))
  apply H.trans
  rw [mul_pow,sq (Real.exp _),←Real.exp_add,mul_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  linarith only [time]
end KS.Stability