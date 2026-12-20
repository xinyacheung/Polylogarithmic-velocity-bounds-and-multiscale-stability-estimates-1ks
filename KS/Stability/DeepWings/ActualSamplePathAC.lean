import KS.Stability.DeepWings.ActualMovingSampleChain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- A genuine Lipschitz receiver samples an absolutely continuous
physical flank trace on a positive closed window. The qualitative
compact-rectangle constants are only used to justify integration. -/
theorem actual_deep_wing_sample_path_ac (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (r : ℝ) (hr : r≠0)
    {a b l u : ℝ} (ap : 0<a) (ab : a≤b) (lu : l≤u)
    (z : ℝ→ℝ) (K : ℝ≥0) (zL : LipschitzOnWith K z (Icc a b))
    (zr : MapsTo z (Icc a b) (Icc l u)) :
    let A := fun s y => physicalKSFlankSample φ hφ
      (centeredLinearizedHeightKernel (physicalFlankKernel r hr) y) s
    AbsolutelyContinuousOnInterval (fun s=>A s (z s)) a b := by
  intro A
  let D := Icc a b ×ˢ Icc l u
  let F := fun p : ℝ×ℝ => deriv (fun s=>A s p.2) p.1
  let G := fun p : ℝ×ℝ => deriv (A p.1) p.2
  obtain ⟨xC,tC⟩ := physicalFlank_joint_fields_on_rect φ hφ r hr ap ab lu
  have gC : ContinuousOn G D := by simpa only [G,D,iteratedDeriv_one] using xC 1
  have fC : ContinuousOn F D := tC
  have cp : IsCompact D := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := (cp.image_of_continuousOn fC.abs).bddAbove
  obtain ⟨C,hC⟩ := (cp.image_of_continuousOn gC.abs).bddAbove
  let P := max 0 B
  let Q := max 0 C
  have pp : 0≤P := le_max_left _ _
  have qp : 0≤Q := le_max_left _ _
  have hor (t : ℝ) (ht : t∈Icc a b) {x y : ℝ} (hx : x∈Icc l u) (hy : y∈Icc l u) :
      ‖A t x-A t y‖≤Q*‖x-y‖ := by
    have H := (physicalKSFlankSample_spatial_jets φ hφ (physicalFlankKernel r hr)
      (physicalFlankKernel_spec r hr).1 (ap.trans_le ht.1) 0).1
    apply (convex_Icc l u).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => H.differentiable (by decide) x) _ hy hx
    intro w hw
    rw [Real.norm_eq_abs]
    exact (hC (mem_image_of_mem (fun p : ℝ×ℝ=>|G p|) (show (t,w)∈D from ⟨ht,hw⟩))).trans
      (le_max_right _ _)
  have ver (y : ℝ) (hy : y∈Icc l u) {t s : ℝ} (ht : t∈Icc a b) (hs : s∈Icc a b) :
      ‖A t y-A s y‖≤P*‖t-s‖ := by
    apply (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (fun w hw=> (physicalKSFlankSample_centered_time_deriv φ hφ (physicalFlankKernel r hr)
        y (ap.trans_le hw.1)).differentiableAt) _ hs ht
    intro w hw
    rw [Real.norm_eq_abs]
    exact (hB (mem_image_of_mem (fun p : ℝ×ℝ=>|F p|) (show (w,y)∈D from ⟨hw,hy⟩))).trans
      (le_max_right _ _)
  let N : ℝ≥0 := ⟨P+Q*K,by positivity⟩
  have HH : LipschitzOnWith N (fun s=>A s (z s)) (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    simp only [dist_eq_norm]
    have hz := zL.dist_le_mul t ht s hs
    rw [dist_eq_norm,dist_eq_norm] at hz
    calc
      _ ≤ ‖A t (z t)-A t (z s)‖+‖A t (z s)-A s (z s)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Q*(K*‖t-s‖)+P*‖t-s‖ := add_le_add
        ((hor t ht (zr ht) (zr hs)).trans (mul_le_mul_of_nonneg_left hz qp)) (ver (z s) (zr hs) ht hs)
      _ = _ := by
        change Q*((K:ℝ)*‖t-s‖)+P*‖t-s‖=(P+Q*(K:ℝ))*‖t-s‖
        ring
  exact (show LipschitzOnWith N (fun s=>A s (z s)) (uIcc a b) by rwa [uIcc_of_le ab]).absolutelyContinuousOnInterval

end KS.Stability
