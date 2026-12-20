import KS.Stability.Estimates.MotherShellWeight
import KS.Stability.Estimates.OneSidedShellBound
import KS.Stability.Estimates.NestedChronologicalShell
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
noncomputable def actualShellJetUpper
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (lm lc dm dc : C(ℝ,ℝ)) (vm vc em ec MU MQ : ℝ) (f g : CellL2)
    (W : ClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lc) (wallTimeCoeffs dc) vc ec MU f)
    (V : ReverseClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lm) (wallTimeCoeffs dm) vm em MQ g)
    (χ1 χ2 : C(ℝ,ℝ)) (Vrel r : ℝ) : ℝ :=
  let θ : ℝ → TimeInterval T := projIcc 0 T.val T.property
  let R := ContinuousLinearMap.adjoint (wallCoordinateTransfer (lc r) (dc r) (lm r) (dm r))
  let p := W.path (θ r)
  let p1 := cellVolterra (W.curvature r)
  let p2 := W.curvature r
  let Z := timeReflection T.val (timeExtend V.ageCurvature)
  let q := R (V.physicalPath (θ r))
  let q1 := (dc r/dm r) • R (cellVolterra (Z r))
  let q2 := (dc r/dm r)^2 • R (Z r)
  let c := (dc r)⁻¹^4
  let k := (dc r)⁻¹^2
  c*(‖p2‖*(2*‖cellMulC χ1 q1‖+‖cellMulC χ2 q‖)) +
    c*(2*(‖p1‖*‖cellMulC χ1 q2‖)+‖p‖*‖cellMulC χ2 q2‖) +
    k*(‖p1‖*‖cellMulC χ1 q‖+‖p‖*‖cellMulC χ1 q1‖) +
    ((Vrel/(dc r))*‖p‖)*‖cellMulC χ1 q‖

theorem actual_shell_jet_upper
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (lm lc dm dc : C(ℝ,ℝ)) (vm vc em ec MU MQ : ℝ) (f g : CellL2)
    (W : ClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lc) (wallTimeCoeffs dc) vc ec MU f)
    (V : ReverseClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lm) (wallTimeCoeffs dm) vm em MQ g)
    (χ1 χ2 : C(ℝ,ℝ)) (Vrel r : ℝ) (hs : 0<s) (hd : 0<dc r) (hV : 0≤Vrel)
    (hU : ∀ z ∈ Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+(projIcc 0 T.val T.property r).val) (lc r+dc r*z)-vc-ec*z| ≤ Vrel) :
    |actualNestedShellDensity lm lc dm dc vm vc em ec MU MQ f g W V χ1 χ2 r| ≤
      actualShellJetUpper lm lc dm dc vm vc em ec MU MQ f g W V χ1 χ2 Vrel r := by
  let θ := projIcc 0 T.val T.property
  have reg := physicalKSHeightSlope_space_contDiff_four φ hφ (add_pos_of_pos_of_nonneg hs (θ r).property.1)
  let U : C(ℝ,ℝ) := ⟨physicalKSHeightSlope φ hφ (s+(θ r).val),reg.continuous⟩
  let b := physicalWallDrift U (lc r) (dc r) vc ec
  have hc : ∀ z ∈ Icc (0:ℝ) 1, |b z|≤Vrel/(dc r) := by
    intro z hz
    change |(vc+ec*z-U (lc r+dc r*z))/(dc r)|≤_
    rw [abs_div,abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ hd.le
    have H := hU z hz
    change |U (lc r+dc r*z)-vc-ec*z|≤Vrel at H
    rw [show vc+ec*z-U (lc r+dc r*z)=-(U (lc r+dc r*z)-vc-ec*z) by ring,abs_neg]
    exact H
  let R := ContinuousLinearMap.adjoint (wallCoordinateTransfer (lc r) (dc r) (lm r) (dm r))
  let p := W.path (θ r)
  let p1 := cellVolterra (W.curvature r)
  let p2 := W.curvature r
  let Z := timeReflection T.val (timeExtend V.ageCurvature)
  let q := R (V.physicalPath (θ r))
  let q1 := (dc r/dm r) • R (cellVolterra (Z r))
  let q2 := (dc r/dm r)^2 • R (Z r)
  let c := (dc r)⁻¹^4
  let k := (dc r)⁻¹^2
  have ib := nested_material_shell_integral U (lc r) (dc r) vc ec χ1 p q
  have H := one_sided_shell_bound c k (by dsimp [c]; positivity)
    (sq_nonneg _) b χ1 χ2 p p1 p2 q q1 q2
  have hb := shell_multiplier_cap b (Vrel/(dc r)) (div_nonneg hV hd.le) hc p
  have id : actualNestedShellDensity lm lc dm dc vm vc em ec MU MQ f g W V χ1 χ2 r =
    -c*inner ℝ p2 ((2:ℝ) • cellMulC χ1 q1+cellMulC χ2 q) +
      c*inner ℝ ((2:ℝ) • cellMulC χ1 p1+cellMulC χ2 p) q2 +
      k*(inner ℝ p1 (cellMulC χ1 q)-inner ℝ (cellMulC χ1 p) q1) -
      inner ℝ (cellMulC b (cellMulC χ1 p)) q := by
    let core := -c*inner ℝ p2 ((2:ℝ) • cellMulC χ1 q1+cellMulC χ2 q) +
      c*inner ℝ ((2:ℝ) • cellMulC χ1 p1+cellMulC χ2 p) q2 +
      k*(inner ℝ p1 (cellMulC χ1 q)-inner ℝ (cellMulC χ1 p) q1)
    exact (congrArg (fun v : ℝ => core+v) ib.symm).trans (sub_eq_add_neg _ _).symm
  rw [id]
  exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (norm_nonneg (cellMulC χ1 q))))
end KS.Stability