import KS.Stability.Reverse.JointPhysicalJetTower
import KS.Stability.Reverse.JointActualNormalizedCurvature
open Set Filter MeasureTheory
namespace KS.Stability

/-- All positive-order jets of the actual normalized discrepancy, retaining
the physical midpoint m, amplitude k³ and phase ξ explicitly. -/
theorem reverse_joint_normalized_shape_jet_identity {φ : H1} {hφ}
    {t k ξ m : ℝ} (tp : 0<t) (kp : 0<k) (n : ℕ) (np : 0<n)
    (Φ : ℝ → ℝ) (cf : ContDiff ℝ n Φ) :
    let U := physicalKSHeightSlope φ hφ t
    let loc := fun y => ξ+k⁻¹*y
    let f := fun y => (U (loc y)-m)/k^3-Φ y
    ContDiff ℝ n f ∧ ∀ x,iteratedDeriv n f x =
      iteratedDeriv n U (loc x)/(k^3*k^n)-iteratedDeriv n Φ x := by
  intro U loc f
  have cu := reverse_joint_physical_positive_jet_smooth φ hφ tp n
  change ContDiff ℝ n U at cu
  have cloc : ContDiff ℝ n loc := contDiff_const.add (contDiff_const.mul contDiff_id)
  let A := fun y => U (loc y)-m
  have cA : ContDiff ℝ n A := (cu.comp cloc).sub contDiff_const
  have shape : f=fun y => (k^3)⁻¹*A y-Φ y := by funext y; dsimp [f,A]; ring
  rw [shape]
  have c₁ : ContDiff ℝ n (fun y => (k^3)⁻¹*A y) := contDiff_const.mul cA
  refine ⟨c₁.sub cf,?_⟩
  intro x
  rw [iteratedDeriv_fun_sub c₁.contDiffAt cf.contDiffAt,iteratedDeriv_const_mul _ cA.contDiffAt]
  have left : ContDiff ℝ n (fun x => U (ξ+x)) := cu.comp (contDiff_const.add contDiff_id)
  have changeC : iteratedDeriv n A x =
      k⁻¹^n*iteratedDeriv n U (loc x) := by
    change iteratedDeriv n (fun s => U (loc s)-(fun _ => m) s) x=_
    have minus := iteratedDeriv_sub (x:=x) (f:=fun z => U (loc z)) (g:=fun _ => m) (cu.comp cloc).contDiffAt contDiff_const.contDiffAt
    change iteratedDeriv n ((fun z => U (loc z))-(fun _ => m)) x=_
    rw [minus,iteratedDeriv_const]
    simp only [ite_eq_right np.ne',sub_zero]
    change iteratedDeriv n (fun s => (fun v => U (ξ+v)) (k⁻¹*s)) x=_
    rw [iteratedDeriv_comp_const_mul left,iteratedDeriv_comp_const_add]
  rw [changeC]
  rw [inv_pow]
  field_simp
end KS.Stability

