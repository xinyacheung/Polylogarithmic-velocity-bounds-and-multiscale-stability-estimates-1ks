import KS.Stability.Reverse.JointLocalPhysicalWing
import KS.Stability.Reverse.JointReceiverForesightOrder
open Set
namespace KS.Stability

/-- The measured finite-envelope slopes on opposite wings bracket the
two actual minimizing speeds at the main receiver, up to the signed
long-age rise fee. The wings need no chosen minimizing labels. -/
theorem reverse_joint_local_main_jump (H G U : ℝ→ℝ)
    {a b h T L J z c d E v w : ℝ} (ab : a≤b) (hp : 0<h) (Tp : 0<T)
    (lp : 0<L) (dp : 0<d) (Ep : 0≤E) (space : h*L<c)
    (hc : ContinuousOn H (Icc a b)) (gc : ContinuousOn G (Icc a b))
    (lip : ∀ y∈Icc a b,∀ z∈Icc a b, |H y-H z|≤L*|y-z|)
    (diff : ∀ z∈Ioo a b,HasDerivAt H (U z) z)
    (ul : ∀ y∈Ioo a b,∀ z∈Ioo a b, |U y-U z|≤J*|y-z|)
    (room : Icc (z-c) (z+c)⊆Ioo (a+4*h*L) (b-4*h*L))
    (close : ∀ x∈Icc (z-c-h*L) (z+c+h*L),
      |finiteProtectedHLValue H a b h x-finiteProtectedHLValue G a b (h+T) x|≤E)
    (hv : v∈Icc a b) (hw : w∈Icc a b)
    (vm : ∀ q∈Icc a b,shallowForesightAction H h z v≤shallowForesightAction H h z q)
    (wm : ∀ q∈Icc a b,shallowForesightAction H h z w≤shallowForesightAction H h z q) :
    let P := deriv (twoFootEnvelopeIn H h a b)
    let fee := (c+h*L)/(h+T)+4*E/d+2*d/h
    (z-v)/h-fee≤P (z-c) ∧ P (z+c)≤(z-w)/h+fee := by
  intro P fee
  have far : 0≤h*L := mul_nonneg hp.le lp.le
  have cp := far.trans space.le
  have ht := add_pos hp Tp
  have conc := actual_deep_wing_finite_foresight_concave ab ht gc
  have rise (x y v w : ℝ) (xy : x<y) (xl : z-c-h*L≤x) (yr : y≤z+c+h*L)
      (length : y-x≤c+h*L) (vI : v∈Icc a b) (wI : w∈Icc a b)
      (vM : ∀ q∈Icc a b,shallowForesightAction H h x v≤shallowForesightAction H h x q)
      (wM : ∀ q∈Icc a b,shallowForesightAction H h y w≤shallowForesightAction H h y q) :
      (y-w)/h-(x-v)/h≤fee := by
    have q := reverse_joint_receiver_foresight_order (finiteProtectedHLValue H a b h)
      (finiteProtectedHLValue G a b (h+T)) hp ht Ep dp xy
      (conc.subset (subset_univ _) (convex_Icc _ _)) (fun t hz => close t ⟨xl.trans hz.1,hz.2.trans yr⟩)
      (actual_deep_wing_finite_foresight_support hp hc vI vM) (actual_deep_wing_finite_foresight_support hp hc wI wM)
    exact q.trans (add_le_add_left (add_le_add_left (div_le_div_of_nonneg_right length ht.le) _) _)
  have both (x : ℝ) (hx : x∈Icc (z-c) (z+c)) := reverse_joint_local_envelope_derivative H U ab hp lp lip diff ul (room hx)
  constructor
  · obtain ⟨_,_,rr,l,hl,r,hr,θ,hθ,lm,rm,blend⟩ := both (z-c) ⟨le_rfl,by linarith⟩
    let X := z-c+h*P (z-c)
    change |X-(z-c)|≤h*L at rr
    have A i hi mi := rise X z i v (by linarith [(abs_le.mp rr).2]) (by linarith [(abs_le.mp rr).1])
      (by linarith) (by linarith [(abs_le.mp rr).1]) hi hv mi vm
    change P (z-c)=(1-θ)*((X-l)/h)+θ*((X-r)/h) at blend
    nlinarith only [blend,mul_le_mul_of_nonneg_left (A l hl lm) (sub_nonneg.mpr hθ.2),
      mul_le_mul_of_nonneg_left (A r hr rm) hθ.1]
  · obtain ⟨_,_,rr,l,hl,r,hr,θ,hθ,lm,rm,blend⟩ := both (z+c) ⟨by linarith,le_rfl⟩
    let X := z+c+h*P (z+c)
    change |X-(z+c)|≤h*L at rr
    have A i hi mi := rise z X w i (by linarith [(abs_le.mp rr).1]) (by linarith)
      (by linarith [(abs_le.mp rr).2]) (by linarith [(abs_le.mp rr).2]) hw hi wm mi
    change P (z+c)=(1-θ)*((X-l)/h)+θ*((X-r)/h) at blend
    nlinarith only [blend,mul_le_mul_of_nonneg_left (A l hl lm) (sub_nonneg.mpr hθ.2),
      mul_le_mul_of_nonneg_left (A r hr rm) hθ.1]

end KS.Stability
