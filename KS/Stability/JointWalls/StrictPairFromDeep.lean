import KS.Stability.JointWalls.LargeRootFromDeep
import KS.Stability.SeparatedScales.PolylogStrictPairReduction
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The outstanding deep-window estimate is sufficient for the original
same-ball, all-horizon, single-exponential physical stability assertion,
using the verified low-norm polylogarithmic background slope theorem. -/
theorem joint_wall_strict_pair_from_deep (R : ℝ≥0) {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (hα : 0<α) (hs : 2*κ<α) (he : 0<4/3-α-2*κ) :
    ∃ ct : ℝ,0<ct ∧ ∀ (floor deep : ℝ),1≤floor → 0≤deep →
    (∀ φ hφ,‖h1D1 φ‖≤(R:ℝ) → ∀ (V₀ : ℝ) (i : ℕ),let V:=scaleAmplitude V₀ (κ/2000)
      1≤V₀ → floor≤V i → JointWallDeepReceiverRate (φ:=φ) (hφ:=hφ) V i d α κ (ct*(V i)^(d-κ)) deep) →
    ∃ C β : ℝ,0<C ∧ 0≤β ∧ ∀ (T : ℝ≥0) (V W : RealH3),
      ‖h1D1 (h3ToH1 V.val)‖≤(R:ℝ) → ‖h1D1 (h3ToH1 W.val)‖≤(R:ℝ) →
      ∀ t : TimeInterval T,h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)-h3D1ToH2 (finiteH3HeightSolutionMap T W t))≤
        C*Real.exp (β*t.val)*h2N2 (h3D1ToH2 (V.val-W.val)) := by
  obtain ⟨ct,tp,reduce⟩:=joint_wall_large_root_from_deep R hk hk₁ D1 budget hα hs he
  refine ⟨ct,tp,?_⟩
  intro floor deep fl dp deepPay
  obtain ⟨m,r,hm,hr,root⟩:=reduce floor deep fl dp
  exact polylog_strict_pair_from_root_rate R m d α κ ct r hm (zero_le_one.trans D1) hα.le hk.le tp hr
    (root (fun φ hφ rad V₀ i cap high=>deepPay φ hφ rad V₀ i (hm.trans cap) high))
end KS.Stability