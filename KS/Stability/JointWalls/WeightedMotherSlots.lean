import KS.Stability.JointWalls.WeightedCellMass
import KS.Stability.Clamped.ReverseAncestorShellBound
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
theorem joint_wall_ancestor_exp_add (B L : C(ℝ,ℝ)) (p : CellL2) :
    ancestorExp L (ancestorExp B p)=ancestorExp (B+L) p := by
  apply Lp.ext
  filter_upwards [cell_mulC_ae (ancestorExpC L) (ancestorExp B p),
    cell_mulC_ae (ancestorExpC B) p,cell_mulC_ae (ancestorExpC (B+L)) p] with x hl hb hs
  change (ancestorExp L (ancestorExp B p)) x=Real.exp (L x)*(ancestorExp B p) x at hl
  change (ancestorExp B p) x=Real.exp (B x)*p x at hb
  change (ancestorExp (B+L) p) x=Real.exp (B x+L x)*p x at hs
  rw [hl,hb,hs,Real.exp_add];ring

/-- The receiving shell uses the actual three raw slots and both Davies
signs. In the closed age-window a factor 96 pays their combined square. -/
theorem joint_wall_weighted_mother_slots (B L R : C(ℝ,ℝ)) (d k : ℝ) (p dp z : CellL2) :
    let E := fun (A : C(ℝ,ℝ)) (v : CellL2) =>
      roughCellPair (fun y => Real.exp (2*(B y+A y))) v v
    let D := fun A => (k^4*E A p+d⁻¹^2*E A dp+d⁻¹^4*E A z)/16
    (motherJetNorm L R d k (ancestorExp B p) (ancestorExp B dp) (ancestorExp B z))^2≤96*(D L+D R) := by
  intro E D
  let N := fun (A : C(ℝ,ℝ)) (v : CellL2) => ‖ancestorExp A (ancestorExp B v)‖
  have sq (A : C(ℝ,ℝ)) (v : CellL2) : (N A v)^2=E A v := by
    dsimp only [N]
    rw [joint_wall_ancestor_exp_add]
    exact joint_wall_weighted_cell_mass (B+A) _ (fun _ _ => rfl) v
  let F := fun A => k^2*N A p+N A dp/d+N A z/d^2
  have eq : motherJetNorm L R d k (ancestorExp B p) (ancestorExp B dp) (ancestorExp B z)=F L+F R := by
    change k^2*(N L p+N R p)+(N L dp+N R dp)/d+(N L z+N R z)/d^2=F L+F R
    dsimp only [F];ring
  have tri (A : C(ℝ,ℝ)) : (F A)^2≤48*D A := by
    simp only [D,←sq]
    dsimp only [F]
    simp only [div_eq_mul_inv,←inv_pow]
    nlinarith only [sq_nonneg (k^2*N A p-N A dp*d⁻¹),sq_nonneg (k^2*N A p-N A z*d⁻¹^2),
      sq_nonneg (N A dp*d⁻¹-N A z*d⁻¹^2)]
  rw [eq]
  nlinarith only [tri L,tri R,sq_nonneg (F L-F R)]
end KS.Stability