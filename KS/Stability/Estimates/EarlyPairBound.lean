import KS.H3ContinuousDependence
open scoped NNReal
namespace KS.Stability

theorem height_endpoint_prefix {a T : ℝ≥0} (ha : a ≤ T) (V : RealH3) (t : TimeInterval T) (ht : t.val=a.val) :
    finiteH3HeightSolutionMap T V t = finiteH3HeightSolutionMap a V (terminalTime a) := by
  have H := DFunLike.congr_fun (h3HeightLift_prefix V.val V.property ha) (terminalTime a)
  have he : prefixTime ha (terminalTime a)=t := Subtype.ext ht.symm
  simpa only [finiteH3HeightSolutionMap,ContinuousMap.comp_apply,he] using H

theorem early_pair_bound (R : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, t ≤ 4 → ∀ V W : RealH3,
      ‖h1D1 (h3ToH1 V.val)‖ ≤ (R:ℝ) → ‖h1D1 (h3ToH1 W.val)‖ ≤ (R:ℝ) →
      h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap t V (terminalTime t))-
        h3D1ToH2 (finiteH3HeightSolutionMap t W (terminalTime t))) ≤ C*h2N2 (h3D1ToH2 (V.val-W.val)) := by
  let K := 2*(finiteComparisonRadius 4 R:ℝ)*h2EndpointTimeBound 0 4*finiteMildLipschitzConstant 4 R
  have hM := (finiteComparisonRadius 4 R).property
  have hD := h2EndpointTimeBound_nonneg 0 4
  have hL := zero_le_one.trans (one_le_finiteMildLipschitzConstant 4 R)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨Real.exp (4/4:ℝ)+K,add_nonneg (Real.exp_pos _).le hK,?_⟩
  intro t ht V W hV hW
  let r : TimeInterval 4 := ⟨t.val,t.property,ht⟩
  have H := h2N2_finiteH3HeightSolutionMap_slope_sub_le 4 R V W hV hW r
  rw [height_endpoint_prefix ht V r rfl,height_endpoint_prefix ht W r rfl] at H
  have he : h1D1 (h3ToH1 V.val)-h1D1 (h3ToH1 W.val)=h2ToL2 (h3D1ToH2 (V.val-W.val)) := by
    rw [map_sub,map_sub,h1D1_h3ToH1,h1D1_h3ToH1]
  rw [he] at H
  have hb := (norm_h2ToL2_le (h3D1ToH2 (V.val-W.val))).trans (norm_le_h2N2 _)
  exact H.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hK)).trans_eq (add_mul ..).symm)

end KS.Stability