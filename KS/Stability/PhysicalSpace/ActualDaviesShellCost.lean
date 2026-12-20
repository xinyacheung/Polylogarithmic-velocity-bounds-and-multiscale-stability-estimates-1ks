import KS.Stability.Estimates.MotherJetShellSlots
import KS.Stability.Estimates.ShellPhysicalScale
import KS.Stability.PhysicalSpace.ActualShellJetUpper
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
noncomputable def childJetNorm (d : ℝ) (p p1 p2 : CellL2) : ℝ :=
  ‖p‖+‖p1‖/d+‖p2‖/d^2
set_option maxHeartbeats 650000 in
theorem actual_davies_shell_cost
    (lm lc dm dc : C(ℝ,ℝ)) (vm vc em ec Mc Mm : ℝ) (f g : CellL2)
    (W : ClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lc) (wallTimeCoeffs dc) vc ec Mc f)
    (V : ReverseClampedEvolution (T := T) φ hφ s (wallTimeCoeffs lm) (wallTimeCoeffs dm) vm em Mm g)
    (hs : 0<s) (hp : ∀ t ∈ Icc 0 T.val,0<dm t ∧ 0<dc t)
    (hn : ∀ t ∈ Icc 0 T.val,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (x y L R : C(ℝ,ℝ)) (k K1 K2 δ r : ℝ) (hk : 1≤k) (h1 : 0≤K1) (h2 : 0≤K2) (hr : r ∈ Icc 0 T.val)
    (hx : ∀ z ∈ Icc (0:ℝ) 1, |x z|≤dc r*K1) (hy : ∀ z ∈ Icc (0:ℝ) 1, |y z|≤(dc r)^2*K2)
    (hsep : ∀ z ∈ Icc (0:ℝ) 1,x z≠0 ∨ y z≠0 →
      let u := (lc r+dc r*z-lm r)/dm r
      δ≤L u ∨ δ≤R u)
    (hU : ∀ z ∈ Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (s+r) (lc r+dc r*z)-vc-ec*z|≤k^3) :
    let t : TimeInterval T := ⟨r,hr⟩
    let X := childJetNorm (dc r) (W.path t) (cellVolterra (W.curvature r)) (W.curvature r)
    let Z := timeReflection T.val (timeExtend V.ageCurvature)
    let Y := motherJetNorm L R (dm r) k (V.physicalPath t) (cellVolterra (Z r)) (Z r)
    |actualNestedShellDensity lm lc dm dc vm vc em ec Mc Mm f g W V x y r|≤
      ((6+k)*K1+2*K2)*X*(Real.exp (-δ)*Y) := by
  intro t X Z Y
  let D := fixedNestedFamily lm lc dm dc hp hn
  let d := dc r
  let p := W.path t
  let p1 := cellVolterra (W.curvature r)
  let p2 := W.curvature r
  have hd : 0<d := (hp r hr).2
  have h0 : ‖p‖≤X := (le_add_of_nonneg_right (div_nonneg (norm_nonneg p1) hd.le)).trans
    (le_add_of_nonneg_right (div_nonneg (norm_nonneg p2) (sq_nonneg d)))
  have hp1 : ‖p1‖/d≤X := (le_add_of_nonneg_left (norm_nonneg p)).trans
    (le_add_of_nonneg_right (div_nonneg (norm_nonneg p2) (sq_nonneg d)))
  have hp2 : ‖p2‖/d^2≤X := le_add_of_nonneg_left (add_nonneg (norm_nonneg p) (div_nonneg (norm_nonneg p1) hd.le))
  obtain ⟨hY,q01,q02,q11,q21,q22⟩ := mother_jet_shell_slots D t x y L R k K1 K2 δ hk h1 h2 hx hy hsep
    (V.physicalPath t) (cellVolterra (Z r)) (Z r)
  have th := projIcc_of_mem T.property hr
  have H := actual_shell_jet_upper lm lc dm dc vm vc em ec Mc Mm f g W V x y (k^3) r hs hd
    (pow_nonneg (zero_le_one.trans hk) _) (by simpa only [th] using hU)
  apply H.trans
  simp only [actualShellJetUpper,th]
  exact shell_physical_scale d (k^3) k K1 K2 X (Real.exp (-δ)*Y) hd (pow_nonneg (zero_le_one.trans hk) _)
    hk le_rfl h1 h2 ((norm_nonneg _).trans h0) hY _ _ _ _ _ _ _ _
    ⟨norm_nonneg _,h0⟩ ⟨norm_nonneg _,by simpa only [mul_comm X] using (div_le_iff₀ hd).mp hp1⟩
    ⟨norm_nonneg _,by simpa only [mul_comm X] using (div_le_iff₀ (sq_pos_of_pos hd)).mp hp2⟩
    ⟨norm_nonneg _,q01⟩ ⟨norm_nonneg _,q02⟩ ⟨norm_nonneg _,q11⟩ ⟨norm_nonneg _,q21⟩ ⟨norm_nonneg _,q22⟩
end KS.Stability