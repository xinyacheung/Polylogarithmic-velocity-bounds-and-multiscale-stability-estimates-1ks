import KS.Stability.Reverse.JointLocalParentGrid
open Set Filter MeasureTheory
open scoped NNReal Topology
namespace KS.Stability

def receiverClamp (S : ℝ) (Z : ℝ→ℝ) (u : ℝ) := Z (max 0 (min S u))

theorem separated_scale_receiver_clamp (H : ℝ→ℝ→ℝ) (a b h S : ℝ) (s0 : 0≤S)
    (Z : ℝ→ℝ) (K : ℝ≥0) (zl : LipschitzOnWith K Z (Icc 0 S)) (vel : actualFiniteMarkerVelocity H a b h S Z) :
    let X:=receiverClamp S Z
    EqOn X Z (Icc 0 S) ∧ LipschitzWith K X ∧ AbsolutelyContinuousOnInterval X 0 S ∧ actualFiniteMarkerVelocity H a b h S X := by
  intro X
  have eq : EqOn X Z (Icc 0 S) := by
    intro t ht;dsimp only [X,receiverClamp];rw [min_eq_right ht.2,max_eq_right ht.1]
  have proj (t : ℝ) : max 0 (min S t)∈Icc 0 S := ⟨le_max_left ..,max_le s0 (min_le_left ..)⟩
  have lips : LipschitzWith K X := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    have d:=zl.dist_le_mul _ (proj t) _ (proj u)
    have h₁:=abs_min_sub_min_le_max S t S u
    have h₂:=abs_max_sub_max_le_max (0:ℝ) (min S t) 0 (min S u)
    simp only [sub_self,abs_zero,max_eq_right (abs_nonneg (t-u)),max_eq_right (abs_nonneg (min S t-min S u))] at h₁ h₂
    exact d.trans (mul_le_mul_of_nonneg_left (h₂.trans h₁) K.property)
  refine ⟨eq,lips,lips.lipschitzOnWith.absolutelyContinuousOnInterval,?_⟩
  filter_upwards [vel,Measure.ae_ne (volume : Measure ℝ) 0,Measure.ae_ne (volume : Measure ℝ) S] with t vv nz neS tin
  have openT : t∈Ioo 0 S := ⟨lt_of_le_of_ne tin.1 nz.symm,lt_of_le_of_ne tin.2 neS⟩
  have germ : X=ᶠ[𝓝 t] Z := by filter_upwards [isOpen_Ioo.mem_nhds openT] with u hu;exact eq (mem_Icc_of_Ioo hu)
  have pay:=vv tin
  rw [eq tin,germ.deriv_eq]
  exact pay

end KS.Stability
