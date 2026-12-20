import KS.Stability.PhysicalSpace.SlopeNearD2
import KS.Stability.Estimates.SingleTimeRealSchur
import KS.Stability.Estimates.ThreeNearFarClocks
open Set MeasureTheory
open scoped NNReal BigOperators
namespace KS.Stability

theorem slope_whole_D2 (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s a : ℝ≥0) (hs : 0 < s) (k : ℝ) (hk : 1 ≤ k) (W B : ℝ) (hW : 24 ≤ W) (hB : 0 ≤ B) :
    let l := slopeNaturalLag k
    let T := a+l
    let r := shiftTime (show a+l ≤ T from le_rfl) (initialTime l)
    116*k^4*T.val ≤ W →
    (∀ v ∈ Icc (s:ℝ) ((s:ℝ)+T.val), ∀ x, |physicalKSHeightSlope φ hφ v x| ≤ k^3) →
    (∀ U : H1, ∀ P : C(TimeInterval T,H1), IsPhysicalLinearizedHeight φ hφ s T U P →
      (∃ L R : ℝ, ∀ᵐ x ∂volume, x ∉ Icc L R → h1ToL2 U x=0) →
      ‖h1ToL2 (P r)‖ ≤ B*‖h1ToL2 U‖) →
    ∀ f : realL2Space, ‖slopeU φ hφ s T f (terminalTime T)‖ ≤
      (3*(1+1536*k*W*B)+1)*‖f‖ := by
  intro l T r hwidth hcap hprim
  let N := 1+1536*k*W*B
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let K := fun i j : ℤ => if 2 ≤ (i-j).natAbs then Real.sqrt 2*Real.exp (-W*(((i-j).natAbs:ℝ)-1)/4) else N
  obtain ⟨hr,hc⟩ := three_near_far_clocks W N hW hN
  let U := (ContinuousMap.evalCLM ℝ (terminalTime T)).comp (slopeU φ hφ s T)
  apply single_time_real_schur 0 W (by linarith) U K (3*N+1) (by positivity) (by
    intro i j; dsimp only [K]; split_ifs <;> positivity) hr hc
  intro i j g hg
  by_cases hh : 2 ≤ (i-j).natAbs
  · simp only [K,ite_eq_left hh]; exact slope_far_window φ hφ s T hs k hk hcap 0 W (by linarith) hwidth i j hh (terminalTime T) g hg
  · let o := (j:ℝ)*W
    have hj : Ico (0+(j:ℝ)*W) (0+((j:ℝ)+1)*W) = Ico o (o+W) := by dsimp [o]; congr 1 <;> ring
    have hi : Ico (o+((i-j:ℤ):ℝ)*W) (o+(((i-j:ℤ):ℝ)+1)*W) = Ico (0+(i:ℝ)*W) (0+((i:ℝ)+1)*W) := by
      dsimp [o]; push_cast; congr 1 <;> ring
    have H := slope_near_D2 φ hφ s a hs k hk o W B hW (i-j) (by omega) g hB hwidth hcap
      (fun V P hp hv => hprim V P hp ⟨_,_,hv⟩) (hj ▸ hg)
    dsimp only at H
    have projEq {E F : Set ℝ} (hE : MeasurableSet E) (hF : MeasurableSet F) (e : E=F) : blockProjection E hE = blockProjection F hF := by subst F; rfl
    rw [projEq _ _ hi] at H
    simpa only [K,ite_eq_right hh,N,U,ContinuousLinearMap.comp_apply,ContinuousMap.evalCLM_apply] using H

end KS.Stability
