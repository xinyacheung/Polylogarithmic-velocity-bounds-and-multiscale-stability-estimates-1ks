import KS.Stability.PhysicalSpace.HeightFifthDerivative
import KS.Stability.Estimates.MixedTimeSpaceDerivative
import KS.Stability.PhysicalSpace.TwoFlankWeight

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- Differentiate the original physical height equation once in
space on the true positive-time trajectory. -/
theorem hasDerivAt_physicalKSHeightSlope_time (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let F := fun s y : ℝ => globalHeightRepresentativeTime φ hφ s y
    let j := fun (n : ℕ) s y => iteratedDeriv n (F s) y
    HasDerivAt (fun τ => physicalKSHeightSlope φ hφ τ x)
      (2*(-2*j 1 t x*j 2 t x-j 3 t x-j 5 t x).re) t := by
  dsimp only
  let F := fun s y : ℝ => globalHeightRepresentativeTime φ hφ s y
  let j := fun (n : ℕ) s y => iteratedDeriv n (F s) y
  let R := fun s y => -(j 1 s y)^2-j 2 s y-j 4 s y
  let Rx := fun s y => -2*j 1 s y*j 2 s y-j 3 s y-j 5 s y
  let D := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  have hc (n : ℕ) (hn : n ≤ 4) : ContinuousOn (Function.uncurry (j n)) D :=
    continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ n hn
  obtain ⟨hc₅,hd₄⟩ := continuousOn_globalHeight_fifthSpatialDerivative φ hφ
  have hc₅' : ContinuousOn (Function.uncurry (j 5)) D := hc₅
  have hR : ContinuousOn (Function.uncurry R) D :=
    (((hc 1 (by norm_num)).pow 2).neg.sub (hc 2 (by norm_num))).sub (hc 4 le_rfl)
  have hRx : ContinuousOn (Function.uncurry Rx) D :=
    (((continuousOn_const.mul (hc 1 (by norm_num))).mul (hc 2 (by norm_num))).sub
      (hc 3 (by norm_num))).sub hc₅'
  have hf (s : ℝ) (hs : 0 < s) := globalHeightRepresentativeTime_spatial_and_timePDE φ hφ s hs
  have hR' (s : ℝ) (hs : 0 < s) (y : ℝ) : HasDerivAt (R s) (Rx s y) y := by
    have hj (n : ℕ) (hn : n < 4) : HasDerivAt (j n s) (j (n+1) s y) y := by
      have hd := ((contDiff_iff_iteratedDeriv (n := (4 : ℕ∞))).mp (hf s hs).1).2 n
        (by exact_mod_cast hn) y
      simpa only [j,iteratedDeriv_succ] using hd.hasDerivAt
    have hj₄ : HasDerivAt (j 4 s) (j 5 s y) y := by
      have h := (hd₄ s hs y).hasDerivAt
      simpa only [j,show (5 : ℕ) = 4+1 by rfl,iteratedDeriv_succ] using h
    have h := (((hj 1 (by norm_num)).pow 2).neg.fun_sub (hj 2 (by norm_num))).fun_sub hj₄
    exact h.congr_deriv (by dsimp only [Rx]; ring)
  have hsub : Ioo (0 : ℝ) (t+1) ×ˢ (univ : Set ℝ) ⊆ D :=
    fun p hp => ⟨hp.1.1,hp.2⟩
  have J := hasDerivAt_spaceDeriv_of_time_equation F R Rx (x := x)
    (show t ∈ Ioo (0 : ℝ) (t+1) from ⟨ht,lt_add_one _⟩)
    (hR.mono hsub) (hRx.mono hsub)
    (fun s hs y => ((hf s hs.1).2 y).1)
    (fun s hs => (hf s hs.1).1.differentiable (by norm_num))
    (fun s hs => hR' s hs.1)
  simpa only [physicalKSHeightSlope,iteratedDeriv_one,F,Rx,j] using hasDerivAt_twiceRe J


end KS.Stability
