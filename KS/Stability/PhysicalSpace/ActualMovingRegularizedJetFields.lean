import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedWindowL2
import KS.Stability.PhysicalSpace.ActualMovingLayeredSignedTimeTrace

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

theorem IsPhysicalLinearizedHeight.actual_moving_jet_box_continuous
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (ρ : Schwartz) (hcρ : HasCompactSupport (ρ : ℝ → ℂ))
    (p s₀ a b c d : ℝ) (ha : (s : ℝ) ≤ a) (hb : b ≤ (s : ℝ)+T) (k : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv k
      (linearizedHeightRegularizedValue φ hφ s T P₀ P
        (centeredLinearizedHeightKernel ρ) z.1) (z.2+p*(z.1-s₀)))
      (Icc a b ×ˢ Icc c d) := by
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
  let shift := fun z : ℝ × ℝ => z.2+p*(z.1-s₀)
  let C := fun z : ℝ × ℝ => (z.1,shift z)
  have hc : Continuous C := continuous_fst.prodMk
    (continuous_snd.add (continuous_const.mul (continuous_fst.sub continuous_const)))
  let t := fun z : ℝ × ℝ => (s : ℝ)+(projIcc 0 (T : ℝ) T.property (z.1-(s : ℝ)) : ℝ)
  let F := fun z : ℝ × ℝ => iteratedDeriv k (V (t z)) z.2
  have hC : Continuous F :=
    hP.regularized_jet_joint_continuous φ hφ s T P₀ P ρ hcρ k
  apply (hC.comp hc).continuousOn.congr
  intro z hz
  have hTime : z.1-(s : ℝ) ∈ Icc 0 (T : ℝ) :=
    ⟨sub_nonneg.mpr (ha.trans hz.1.1),by linarith only [hz.1.2,hb]⟩
  have hProj : (Set.projIcc (0 : ℝ) (T : ℝ) T.property (z.1-(s : ℝ)) : ℝ) =
      z.1-(s : ℝ) := congrArg Subtype.val
        (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property hTime)
  have ht : t z=z.1 := by
    change (s : ℝ)+(Set.projIcc (0 : ℝ) (T : ℝ) T.property (z.1-(s : ℝ)) : ℝ)=z.1
    rw [hProj]
    ring
  change iteratedDeriv k (V z.1) (shift z)=iteratedDeriv k (V (t z)) (shift z)
  rw [ht]


end KS.Stability
