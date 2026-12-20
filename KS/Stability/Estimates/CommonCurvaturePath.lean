import KS.Stability.Clamped.CurvatureSlicesReconstruct
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
local instance : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure]⟩
structure CurvaturePath (T : ℝ≥0) where
  path : TimeInterval T → CellL2
  curvature : TimeL2 T
  weakContinuous : ∀ x : CellL2, Continuous (fun t => inner ℝ (path t) x)
  curvatureIdentity : ∀ (g : TimeInterval T → ℝ → ℝ) (G D : C(TimeInterval T,CellL2)),
    (∀ t,ContDiff ℝ 2 (g t)) → (∀ t,(G t : ℝ → ℝ) =ᵐ[cellMeasure] g t) →
    (∀ t,(D t : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 (g t)) →
    inner ℝ curvature (timeLift G) = ∫ r in (0:ℝ)..T.val,
      inner ℝ (path (projIcc 0 T.val T.property r)) (D (projIcc 0 T.val T.property r))
theorem CurvaturePath.time_test
    (W : CurvaturePath T)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (x y : CellL2)
    (hx : (x : ℝ → ℝ) =ᵐ[cellMeasure] g)
    (hy : (y : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 g)
    (a : C(TimeInterval T,ℝ)) :
    (∫ r, a (projIcc 0 T.val T.property r) * inner ℝ (W.curvature r) x
      ∂timeMeasure T) =
    ∫ r, a (projIcc 0 T.val T.property r) *
      inner ℝ (W.path (projIcc 0 T.val T.property r)) y ∂timeMeasure T := by
  let G : C(TimeInterval T,CellL2) := ⟨fun t => a t • x,a.continuous.smul continuous_const⟩
  let D : C(TimeInterval T,CellL2) := ⟨fun t => a t • y,a.continuous.smul continuous_const⟩
  have hG (t : TimeInterval T) : (G t : ℝ → ℝ) =ᵐ[cellMeasure] fun z => a t*g z := by
    filter_upwards [Lp.coeFn_smul (a t) x,hx] with z h1 h2
    change (a t • x) z=a t*g z
    rw [h1]; simp only [Pi.smul_apply,smul_eq_mul,h2]
  have hD (t : TimeInterval T) : (D t : ℝ → ℝ) =ᵐ[cellMeasure]
      iteratedDeriv 2 (fun z => a t*g z) := by
    filter_upwards [Lp.coeFn_smul (a t) y,hy] with z h1 h2
    change (a t • y) z=iteratedDeriv 2 (fun z => a t*g z) z
    rw [h1]; simp only [Pi.smul_apply,smul_eq_mul,h2,iteratedDeriv_const_mul_field]
  have H := W.curvatureIdentity (fun t z => a t*g z) G D
    (fun _ => contDiff_const.mul hg) hG hD
  rw [MeasureTheory.L2.inner_def,intervalIntegral.integral_of_le T.property] at H
  calc
    _ = ∫ r,inner ℝ (W.curvature r) ((timeLift G) r) ∂timeMeasure T := by
      apply integral_congr_ae
      filter_upwards [time_lift_ae G] with r hr
      rw [hr]; simp only [G,ContinuousMap.coe_mk,real_inner_smul_right]
    _ = _ := H
    _ = _ := by simp only [D,ContinuousMap.coe_mk,real_inner_smul_right,timeMeasure]


theorem CurvaturePath.slice_test
    (W : CurvaturePath T)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (x y : CellL2)
    (hx : (x : ℝ → ℝ) =ᵐ[cellMeasure] g)
    (hy : (y : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 g) :
    ∀ᵐ r ∂timeMeasure T, inner ℝ (W.curvature r) x =
      inner ℝ (W.path (projIcc 0 T.val T.property r)) y := by
  have hleft : Integrable (fun r => inner ℝ (W.curvature r) x) (timeMeasure T) :=
    (MemLp.integrable (by norm_num : (1:ENNReal) ≤ 2) (Lp.memLp W.curvature)).inner_const x
  have hright : Integrable (fun r => inner ℝ (W.path (projIcc 0 T.val T.property r)) y)
      (timeMeasure T) :=
    ((W.weakContinuous y).comp continuous_projIcc).integrableOn_Ioc
  apply ae_eq_of_integral_contDiff_smul_eq hleft.locallyIntegrable hright.locallyIntegrable
  intro a ha _
  let A : C(TimeInterval T,ℝ) := ⟨fun t => a t.val,ha.continuous.comp continuous_subtype_val⟩
  have H := CurvaturePath.time_test W g hg x y hx hy A
  have hA : ∀ᵐ r ∂timeMeasure T,A (projIcc 0 T.val T.property r)=a r := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T.val))] with r hr
    simp only [A,ContinuousMap.coe_mk,projIcc_of_mem T.property ⟨hr.1.le,hr.2⟩]
  calc
    _ = ∫ r,A (projIcc 0 T.val T.property r)*inner ℝ (W.curvature r) x ∂timeMeasure T := by
      apply integral_congr_ae
      filter_upwards [hA] with r hr
      simp only [hr,smul_eq_mul]
    _ = _ := H
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hA] with r hr
      simp only [hr,smul_eq_mul]


theorem CurvaturePath.green_test
    (W : CurvaturePath T) (q : C(ℝ,ℝ)) :
    ∀ᵐ r ∂timeMeasure T,
      inner ℝ (curvatureReconstruct (W.curvature r)) (cellRestrict q) =
      inner ℝ (W.path (projIcc 0 T.val T.property r)) (cellRestrict q) := by
  obtain ⟨hg,_,_,_,_,hg4⟩ := clamped_green_inverse q.continuous
  have hg2 : ContDiff ℝ 2 (iteratedDeriv 2 (cellGreen q)) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      (show ContDiff ℝ 2 (deriv (deriv (cellGreen q))) from hg.deriv'.deriv')
  have eqn : iteratedDeriv 2 (iteratedDeriv 2 (cellGreen q))=q := by
    exact Eq.trans (by simp only [iteratedDeriv_succ,iteratedDeriv_zero] :
      iteratedDeriv 2 (iteratedDeriv 2 (cellGreen q))=iteratedDeriv 4 (cellGreen q)) hg4
  have hx : (cellResolventD2 (cellRestrict q) : ℝ → ℝ) =ᵐ[cellMeasure]
      iteratedDeriv 2 (cellGreen q) := by
    rw [resolvent_on_continuous]
    exact green_jet_rep 2 _ q
  have hy : (cellRestrict q : ℝ → ℝ) =ᵐ[cellMeasure]
      iteratedDeriv 2 (iteratedDeriv 2 (cellGreen q)) := by
    rw [eqn]; exact cell_restrict_ae q
  have H := CurvaturePath.slice_test W _ hg2 _ _ hx hy
  filter_upwards [H] with r hr
  exact (ContinuousLinearMap.adjoint_inner_left cellResolventD2 _ _).trans hr

/-- One common null set gives the actual Hilbert-space reconstruction, not
just an identity for each separately fixed test. -/
theorem CurvaturePath.reconstruction
    (W : CurvaturePath T) :
    ∀ᵐ r ∂timeMeasure T,
      curvatureReconstruct (W.curvature r) =
        W.path (projIcc 0 T.val T.property r) := by
  classical
  let : SecondCountableTopology CellL2 := cell_second_countable
  obtain ⟨S,hS,hcount,hdense⟩ := cell_restrict_dense.exists_countable_dense_subset
  let : Countable S := hcount.to_subtype
  have H (q : S) : ∀ᵐ r ∂timeMeasure T,
      inner ℝ (curvatureReconstruct (W.curvature r)) q.val =
      inner ℝ (W.path (projIcc 0 T.val T.property r)) q.val := by
    obtain ⟨g,hg⟩ := hS q.property
    rw [← hg]
    exact CurvaturePath.green_test W g
  filter_upwards [ae_all_iff.mpr H] with r hr
  apply ext_inner_right ℝ
  intro q
  exact hdense.denseRange_val.induction_on q (isClosed_eq (by fun_prop) (by fun_prop)) hr


theorem CurvaturePath.uniform_test
    (W : CurvaturePath T) :
    ∀ᵐ r ∂timeMeasure T, ∀ (g : ℝ → ℝ), ContDiff ℝ 2 g →
      ∀ (x y : CellL2),
      ((x : ℝ → ℝ) =ᵐ[cellMeasure] g) →
      ((y : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 g) →
      inner ℝ (W.curvature r) x = inner ℝ (W.path (projIcc 0 T.val T.property r)) y := by
  classical
  let : SecondCountableTopology CellL2 := cell_second_countable
  let S : Set (CellL2 × CellL2) := {p | ∃ g : ℝ → ℝ,
    ContDiff ℝ 2 g ∧ ((p.1 : ℝ → ℝ) =ᵐ[cellMeasure] g) ∧
      ((p.2 : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 g)}
  obtain ⟨D,hcount,hsub,hclosure⟩ := TopologicalSpace.exists_countable_dense_subset S
  let : Countable D := hcount.to_subtype
  have H (q : D) : ∀ᵐ r ∂timeMeasure T,
      inner ℝ (W.curvature r) q.val.1 =
      inner ℝ (W.path (projIcc 0 T.val T.property r)) q.val.2 := by
    obtain ⟨g,hg,hx,hy⟩ := hsub q.property
    exact CurvaturePath.slice_test W g hg _ _ hx hy
  filter_upwards [ae_all_iff.mpr H] with r hr
  have hclosed : IsClosed {p : CellL2 × CellL2 |
      inner ℝ (W.curvature r) p.1 =
      inner ℝ (W.path (projIcc 0 T.val T.property r)) p.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hall := hclosure.trans (closure_minimal (fun q hq => hr ⟨q,hq⟩) hclosed)
  intro g hg x y hx hy
  exact hall (show (x,y) ∈ S from ⟨g,hg,hx,hy⟩)



end KS.Stability