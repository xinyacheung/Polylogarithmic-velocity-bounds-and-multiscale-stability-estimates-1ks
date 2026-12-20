import KS.Stability.Clamped.ReverseLocalRoughMultiplier
import KS.Stability.Estimates.WeakTestDensityLimit

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

private theorem rough_congr {f g : ℝ → ℝ} (h : f =ᵐ[cellMeasure] g) (p z : CellL2) :
    roughCellPair f p z=roughCellPair g p z :=
  integral_congr_ae (h.mono (fun _ hx => congrArg (·*_) hx))

/-- The three spatial slots of the true four-slot time law are the
force paired with the actual curvature of the weighted clamped test. -/
theorem reverse_actual_spatial_slots {p dp z : CellL2} (H : CellZeroTraceJet p dp z)
    (F : CellL2) (B A : C(ℝ,ℝ)) (hB : ∀ x,HasDerivAt B (A x) x)
    {K : ℝ≥0} (hA : LipschitzWith K A) (q : ℝ → ℝ)
    (he : EqOn q (fun y => Real.exp (B y)) (Ioo 0 1)) :
    let E := ancestorExpC B
    let hD := (ancestor_exp_rough_qualification B A hB hA).2.2
    let P := ancestorExp B p
    let D := cellMulC E dp+cellMulC (E*A) p
    let Z := cellMulC E z+(2:ℝ) • cellMulC (E*A) dp+weakDerivProduct (E*A) hD p
    CellZeroTraceJet P D Z ∧
      roughCellPair q F z+2*roughCellPair (deriv q) F dp+
        roughCellPair (deriv (deriv q)) F p=inner ℝ F Z := by
  intro E hD P D Z
  refine ⟨ancestor_exp_rough_jet H B A hB hA,?_⟩
  have Y : ∀ᵐ y ∂cellMeasure,y∈Ioo (0:ℝ) 1 := by
    change ∀ᵐ y ∂(volume.restrict (Ioc (0:ℝ) 1)),_
    rw [←restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have h0 (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : q =ᶠ[𝓝 x] E :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun y hy => he hy)
  have E' (x : ℝ) : HasDerivAt E ((E*A) x) x := by
    simpa only [E,ancestorExpC,ContinuousMap.coe_mk,ContinuousMap.mul_apply,mul_comm] using (hB x).exp
  have h1 (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : deriv q x=(E*A) x :=
    (h0 x hx).deriv_eq.trans (E' x).deriv
  have h2 (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : deriv (deriv q) x=deriv (fun y => (E*A) y) x := by
    have H : deriv q =ᶠ[𝓝 x] (fun y => (E*A) y) := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun y hy => h1 y hy)
    exact H.deriv_eq
  have d2pair : inner ℝ F (weakDerivProduct (E*A) hD p)=roughCellPair (deriv ((E*A):ℝ → ℝ)) F p := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [weak_deriv_product_ae (E*A) hD p] with x hx
    simp only [Real.inner_apply,hx,ContinuousMap.coe_mul]
    ring
  dsimp only [Z]
  rw [inner_add_right,inner_add_right,real_inner_smul_right,cell_pair_as_rough_pair,
    cell_pair_as_rough_pair,d2pair]
  rw [rough_congr (Y.mono (fun y hy => he hy)) F z,rough_congr (Y.mono (fun y hy => h1 y hy)) F dp,
    rough_congr (Y.mono (fun y hy => h2 y hy)) F p]
  rfl
end KS.Stability
