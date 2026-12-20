import KS.Stability.Reverse.JointLocalPhysicalJoint
import KS.Stability.PhysicalSpace.ActualNormalizedCutoffSources
import KS.Stability.Estimates.FixedCompactFourierData

open Set Filter MeasureTheory
open scoped FourierTransform ContDiff Topology BigOperators

namespace KS.Stability

/-- All terminal cutoff jets have true joint continuity before any
quantitative estimate; the cutoff is exactly one on the interior. -/
theorem reverse_joint_local_cutoff_joint (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ r : ℝ) (χ : ℝ → ℝ)
    (hχ : ContDiff ℝ 6 χ) (j : ℕ) (hj : j ≤ 6) :
    let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
    let f := fun t x => ((χ x*V t x : ℝ) : ℂ)
    ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv j (f z.1) z.2)
      {z : ℝ × ℝ | 0 < s+r^4*z.1} := by
  dsimp only
  let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
  let f := fun t x => ((χ x*V t x : ℝ) : ℂ)
  let S := {z : ℝ × ℝ | 0 < s+r^4*z.1}
  let K := fun i : ℕ => fun z : ℝ × ℝ =>
    (j.choose i : ℝ)*iteratedDeriv i χ z.2*iteratedDeriv (j-i) (V z.1) z.2
  have hc (i : ℕ) (hi : i ∈ Finset.range (j+1)) : ContinuousOn (K i) S := by
    have hi₀ : i ≤ 6 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
    have h₀ := ((hχ.continuous_iteratedDeriv i (by exact_mod_cast hi₀)).comp continuous_snd).continuousOn (s := S)
    have h₁ := reverse_joint_local_normalized_joint φ hφ p s x₀ r (j-i) ((Nat.sub_le _ _).trans hj)
    exact (continuousOn_const.mul h₀).mul h₁
  have hsum : ContinuousOn (fun z => ∑ i ∈ Finset.range (j+1), K i z) S :=
    continuousOn_finsetSum _ (fun i hi => hc i hi)
  apply (Complex.continuous_ofReal.comp_continuousOn hsum).congr
  intro z hz
  have Hv : ContDiff ℝ j (V z.1) :=
    (reverse_joint_local_normalized_smooth (φ:=φ) (hφ:=hφ) hz).of_le (by exact_mod_cast hj)
  have hcj : ContDiff ℝ j χ := hχ.of_le (by exact_mod_cast hj)
  have Ef : f z.1 = fun y => ((χ * V z.1) y : ℂ) := by rfl
  change iteratedDeriv j (f z.1) z.2 = _
  rw [Ef]
  calc
    _ = ((iteratedDeriv j (χ*V z.1) z.2 : ℝ) : ℂ) :=
      congrFun (iteratedDeriv_comp_coeReal (χ*V z.1) j (hcj.mul Hv)) z.2
    _ = _ := by rw [iteratedDeriv_mul hcj.contDiffAt Hv.contDiffAt]; rfl

theorem reverse_joint_local_cutoff_inner (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ r t x : ℝ) (χ : ℝ → ℝ)
    (hone : ∀ y ∈ Ioo (-1 : ℝ) 1, χ y = 1) (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hj : j ≤ 6) (hPos : 0 < s+r^4*t) :
    let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
    iteratedDeriv j (fun y => ((χ y*V t y : ℝ) : ℂ)) x =
      ((iteratedDeriv j (V t) x : ℝ) : ℂ) := by
  dsimp only
  let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
  have hn : ∀ᶠ y in 𝓝 x, y ∈ Ioo (-1 : ℝ) 1 := Ioo_mem_nhds hx.1 hx.2
  have H : (fun y => ((χ y*V t y : ℝ) : ℂ)) =ᶠ[𝓝 x] fun y => (V t y : ℂ) :=
    hn.mono fun y hy => by
      change (((χ y*V t y : ℝ) : ℂ)) = (V t y : ℂ)
      rw [hone y hy,one_mul]
  have hc : ContDiff ℝ j (V t) :=
    (reverse_joint_local_normalized_smooth (φ:=φ) (hφ:=hφ) hPos).of_le (by exact_mod_cast hj)
  rw [H.iteratedDeriv_eq,congrFun (iteratedDeriv_comp_coeReal _ j hc) x]


end KS.Stability
