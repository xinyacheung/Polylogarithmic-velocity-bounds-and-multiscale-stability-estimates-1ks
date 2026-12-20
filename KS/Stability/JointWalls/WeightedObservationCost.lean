import KS.Stability.Clamped.ReverseAncestorShellBound
import KS.Stability.Estimates.ObservationShellJetUpper
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
set_option maxHeartbeats 650000 in
theorem joint_wall_weighted_observation_cost
    (lm lc dm dc : C(ℝ,ℝ)) (vm vc em ec Mc Mm : ℝ) (f g : CellL2)
    (W : ClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lc) (wallTimeCoeffs dc) vc ec Mc f)
    (V : ReverseClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lm) (wallTimeCoeffs dm) vm em Mm g)
    (hs : 0<s) (hp : ∀ t ∈ Icc 0 T.val,0<dm t ∧ 0<dc t)
    (hn : ∀ t ∈ Icc 0 T.val,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (B : C(ℝ,ℝ)) (x y qt L R : C(ℝ,ℝ)) (u k K1 K2 δ r : ℝ) (hk : 1≤k) (h1 : 0≤K1) (h2 : 0≤K2) (hr : r ∈ Icc 0 T.val)
    (hx : ∀ z ∈ Icc (0:ℝ) 1, |x z|≤dc r*K1) (hy : ∀ z ∈ Icc (0:ℝ) 1, |y z|≤(dc r)^2*K2)
    (hsep : ∀ z ∈ Icc (0:ℝ) 1,x z≠0 ∨ y z≠0 →
      let u := (lc r+dc r*z-lm r)/dm r
      δ≤L u ∨ δ≤R u)
    (hqt : ∀ z,qt z=(vc+ec*z-u)/(dc r)*x z)
    (hU : ∀ z ∈ Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (s+r) (lc r+dc r*z)-u|≤k^3) :
    let t : TimeInterval T := ⟨r,hr⟩
    let z := timeReflection T.val (timeExtend V.ageCurvature)
    let Bc := ancestorPhysical B (lc r) (dc r)
    let Bm := ancestorPhysical B (lm r) (dm r)
    let X := childJetNorm (dc r) (ancestorExp (-Bc) (W.path t)) (ancestorExp (-Bc) (cellVolterra (W.curvature r))) (ancestorExp (-Bc) (W.curvature r))
    let Y := motherJetNorm L R (dm r) k (ancestorExp Bm (V.physicalPath t)) (ancestorExp Bm (cellVolterra (z r))) (ancestorExp Bm (z r))
    |observationShellDensity lm lc dm dc vm vc em ec Mc Mm f g W V x y qt r|≤((6+k)*K1+2*K2)*X*(Real.exp (-δ)*Y) := by
  intro t z Bc Bm X Y
  have hd : 0<dc r := (hp r hr).2
  let θ := projIcc 0 T.val T.property
  have reg := physicalKSHeightSlope_space_contDiff_four φ hφ (add_pos_of_pos_of_nonneg hs (θ r).property.1)
  let U : C(ℝ,ℝ) := ⟨physicalKSHeightSlope φ hφ (s+(θ r).val),reg.continuous⟩
  let b := physicalWallDrift U (lc r) (dc r) u 0
  have hc : ∀ z ∈ Icc (0:ℝ) 1, |b z|≤(k^3)/(dc r) := by
    intro z hz
    change |(u+0*z-U (lc r+dc r*z))/(dc r)|≤_
    rw [abs_div,abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ hd.le
    have eqt : (θ r).val=r := congrArg Subtype.val (projIcc_of_mem T.property hr)
    rw [show u+0*z-U (lc r+dc r*z)=-(U (lc r+dc r*z)-u) by ring,abs_neg]
    change |physicalKSHeightSlope φ hφ (s+(θ r).val) (lc r+dc r*z)-u|≤k^3
    simpa only [eqt] using hU z hz
  let Rev := ContinuousLinearMap.adjoint (wallCoordinateTransfer (lc r) (dc r) (lm r) (dm r))
  let p := W.path (θ r)
  let p1 := cellVolterra (W.curvature r)
  let p2 := W.curvature r
  let Z := timeReflection T.val (timeExtend V.ageCurvature)
  let q := Rev (V.physicalPath (θ r))
  let q1 := (dc r/dm r) • Rev (cellVolterra (Z r))
  let q2 := (dc r/dm r)^2 • Rev (Z r)
  let c := (dc r)⁻¹^4
  let kk := (dc r)⁻¹^2
  have ib := nested_material_shell_integral U (lc r) (dc r) vc ec x p q
  have id : observationShellDensity lm lc dm dc vm vc em ec Mc Mm f g W V x y qt r =
    -c*inner ℝ p2 ((2:ℝ) • cellMulC x q1+cellMulC y q) +
      c*inner ℝ ((2:ℝ) • cellMulC x p1+cellMulC y p) q2 +
      kk*(inner ℝ p1 (cellMulC x q)-inner ℝ (cellMulC x p) q1) -
      inner ℝ (cellMulC b (cellMulC x p)) q := by
    let core := -c*inner ℝ p2 ((2:ℝ) • cellMulC x q1+cellMulC y q) +
      c*inner ℝ ((2:ℝ) • cellMulC x p1+cellMulC y p) q2 +
      kk*(inner ℝ p1 (cellMulC x q)-inner ℝ (cellMulC x p) q1)
    let b₀ := physicalWallDrift U (lc r) (dc r) vc ec
    have hv : cellMulC b₀ (cellMulC x p)-cellMulC qt p=cellMulC b (cellMulC x p) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (cellMulC b₀ (cellMulC x p)) (cellMulC qt p),
        cell_mulC_ae b₀ (cellMulC x p),cell_mulC_ae b (cellMulC x p),
        cell_mulC_ae qt p,cell_mulC_ae x p] with y Hs H₀ H₁ H₂ H₃
      rw [Hs,Pi.sub_apply,H₀,H₁,H₂,H₃,hqt]
      change (vc+ec*y-U (lc r+dc r*y))/(dc r)*(x y*p y)-(vc+ec*y-u)/(dc r)*x y*p y=
        (u+0*y-U (lc r+dc r*y))/(dc r)*(x y*p y)
      ring
    have he := congrArg (fun w : CellL2 => inner ℝ w q) hv
    simp only [inner_sub_left] at he
    change (core+_)+inner ℝ (cellMulC qt p) q=core-inner ℝ (cellMulC b (cellMulC x p)) q
    change -inner ℝ (cellMulC b₀ (cellMulC x p)) q=_ at ib
    change (core+(∫ z in (0:ℝ)..1,(U (lc r+dc r*z)-vc-ec*z)/dc r*x z*p z*q z))+inner ℝ (cellMulC qt p) q=_
    rw [←ib]
    linarith only [he]
  rw [id]
  let D := fixedNestedFamily lm lc dm dc hp hn
  have pay := ancestor_actual_shell_bound D t B b x y L R k K1 K2 δ hk h1 h2 hx hy hc hsep
    (W.path t) (cellVolterra (W.curvature r)) (W.curvature r) (V.physicalPath t) (cellVolterra (Z r)) (Z r)
  have th : θ r=t := projIcc_of_mem T.property hr
  dsimp only [p,p1,p2,q,q1,q2]
  rw [th]
  exact pay
end KS.Stability