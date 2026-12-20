import KS.Stability.Reverse.JointLocalMarkerOrder
import KS.Stability.DeepWings.ActualProtectedCapture
open Set Filter MeasureTheory
open scoped Topology
open scoped NNReal
namespace KS.Stability

/-- Either side of a true strong two-foot track attracts an arbitrary
convex finite-foot marker. Only short-age order is needed once their
separation is smaller than hA/4. -/
theorem reverse_joint_local_strong_attractor (H : ℝ→ℝ) {a b h y z dy dz l r A : ℝ}
    (hp : 0<h) (_Ap : 0<A) (hc : ContinuousOn H (Icc a b))
    (hl : l∈Icc a b) (hr : r∈Icc a b)
    (lm : ∀ q∈Icc a b,shallowForesightAction H h z l≤shallowForesightAction H h z q)
    (rm : ∀ q∈Icc a b,shallowForesightAction H h z r≤shallowForesightAction H h z q)
    (marker : ∃ f∈Icc a b,∃ g∈Icc a b,∃ θ∈Icc (0:ℝ) 1,
      (∀ q∈Icc a b,shallowForesightAction H h y f≤shallowForesightAction H h y q) ∧
      (∀ q∈Icc a b,shallowForesightAction H h y g≤shallowForesightAction H h y q) ∧
      dy=θ*((y-f)/h)+(1-θ)*((y-g)/h))
    (jump : A≤((z-l)/h-(z-r)/h)/2)
    (mid : |dz-((z-l)/h+(z-r)/h)/2|≤A/4) (near : |y-z|≤h*A/4) :
    (z<y → dy-dz≤-(A/2)) ∧ (y<z → dz-dy≤-(A/2)) := by
  have pure (f : ℝ) (hf : f∈Icc a b)
      (fm : ∀ q∈Icc a b,shallowForesightAction H h z f≤shallowForesightAction H h z q) :
      ∃ s∈Icc a b,∃ t∈Icc a b,∃ θ∈Icc (0:ℝ) 1,
        (∀ q∈Icc a b,shallowForesightAction H h z s≤shallowForesightAction H h z q) ∧
        (∀ q∈Icc a b,shallowForesightAction H h z t≤shallowForesightAction H h z q) ∧
        (z-f)/h=θ*((z-s)/h)+(1-θ)*((z-t)/h) :=
    ⟨f,hf,f,hf,0,⟨le_rfl,zero_le_one⟩,fm,fm,by ring⟩
  have nR : (y-z)/h≤A/4 := (div_le_iff₀ hp).mpr (by nlinarith only [(abs_le.mp near).2])
  have nL : (z-y)/h≤A/4 := (div_le_iff₀ hp).mpr (by nlinarith only [(abs_le.mp near).1])
  constructor
  · intro zy
    have order := reverse_joint_local_marker_order H hp zy hc (p:=(z-r)/h) (q:=dy) (by
      intro q hq; rcases Set.mem_insert_iff.mp hq with rfl|e
      · exact pure r hr rm
      · rcases Set.mem_singleton_iff.mp e with rfl; exact marker)
    linarith only [order,nR,jump,(abs_le.mp mid).1]
  · intro yz
    have order := reverse_joint_local_marker_order H hp yz hc (p:=dy) (q:=(z-l)/h) (by
      intro q hq; rcases Set.mem_insert_iff.mp hq with rfl|e
      · exact marker
      · rcases Set.mem_singleton_iff.mp e with rfl; exact pure l hl lm)
    linarith only [order,nL,jump,(abs_le.mp mid).2]

/-- Capture of one genuine marker from either side. W may be chosen
strictly below the short-age attracting radius. -/
theorem reverse_joint_local_two_sided_capture (Y Z : ℝ→ℝ) {s t A W : ℝ}
    (st : s≤t) (Ap : 0<A) (Ky Kz : ℝ≥0)
    (yl : LipschitzOnWith Ky Y (Icc s t)) (zl : LipschitzOnWith Kz Z (Icc s t))
    (near : |Y s-Z s|<W) (budget : |Y s-Z s|≤(A/2)*(t-s))
    (flow : ∀ᵐ τ ∂(volume.restrict (Ioc s t)),
      |Y τ-Z τ|<W → (Z τ<Y τ → deriv Y τ-deriv Z τ≤-(A/2)) ∧
        (Y τ<Z τ → deriv Z τ-deriv Y τ≤-(A/2))) :
    Y t=Z t := by
  let gap := fun τ => |Y τ-Z τ|
  have gl : LipschitzOnWith (Ky+Kz) gap (Icc s t) := by
    apply LipschitzOnWith.of_dist_le_mul; intro u hu v hv
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans ((yl.sub zl).dist_le_mul u hu v hv)
  have yO := yl.mono (show Ioo s t⊆Icc s t from Ioo_subset_Icc_self)
  have zO := zl.mono (show Ioo s t⊆Icc s t from Ioo_subset_Icc_self)
  have hit := actual_deep_wing_protected_capture st (half_pos Ap) gap (Ky+Kz) gl
    (fun τ _ => abs_nonneg _) near budget (by
      rw [←restrict_Ioo_eq_restrict_Ioc] at flow ⊢
      filter_upwards [flow,ae_restrict_of_ae yO.ae_differentiableWithinAt_of_mem_real,
        ae_restrict_of_ae zO.ae_differentiableWithinAt_of_mem_real,ae_restrict_mem measurableSet_Ioo] with τ step yd zd hτ pp Wp
      have n := Ioo_mem_nhds hτ.1 hτ.2
      have yd' := ((yd hτ).differentiableAt n).hasDerivAt
      have zd' := ((zd hτ).differentiableAt n).hasDerivAt
      rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp pp)) with yz|zy
      · have eq : gap=ᶠ[𝓝 τ] (fun u => Z u-Y u) := by
          filter_upwards [yd'.continuousAt.eventually_lt zd'.continuousAt yz] with u hu
          dsimp only [gap]; rw [abs_of_neg (sub_neg.mpr hu),neg_sub]
        rw [eq.deriv_eq,(zd'.fun_sub yd').deriv]; exact (step Wp).2 yz
      · have eq : gap=ᶠ[𝓝 τ] (fun u => Y u-Z u) := by
          filter_upwards [zd'.continuousAt.eventually_lt yd'.continuousAt zy] with u hu
          exact abs_of_pos (sub_pos.mpr hu)
        rw [eq.deriv_eq,(yd'.fun_sub zd').deriv]; exact (step Wp).1 zy)
  exact sub_eq_zero.mp (abs_eq_zero.mp hit)

end KS.Stability


