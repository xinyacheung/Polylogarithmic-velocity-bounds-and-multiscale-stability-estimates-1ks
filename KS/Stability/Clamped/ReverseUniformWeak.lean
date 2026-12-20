import KS.Stability.Clamped.ReversePathPairing
import KS.Stability.Clamped.AdjointCurve
import KS.Stability.Clamped.CompactTests
open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0}

theorem reverse_uniform_weak (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (f : CellL2)
    (A : ReverseApproximation d hd (pulledPhysicalSlope φ hφ s hs l d) v e M f)
    (K : Set CellL2) (hK : IsCompact K) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ S : TestFamily in (testFilter : Filter TestFamily),∀ t : TimeInterval T,∀ x ∈ K,
      |inner ℝ ((A.sectionPath S).path t.val) x-inner ℝ (A.trace t) x| < ε := by
  obtain ⟨B,hB,hW,hP⟩ := A.uniform_mass
  apply uniform_compact_tests _ _ _ B hB hP hW _ clamped_smooth_dense _ K hK ε hε
  intro x hx
  obtain ⟨g,hg,h0,h1,d0,d1,ha⟩ := hx
  have rep : ClampedRep x g := ⟨hg.of_le (by decide),h0,h1,d0,d1,ha⟩
  obtain ⟨G₀,hG₀⟩ := actual_primal_curve φ hφ s hs l d hd v e g hg
  let G := G₀.comp (timeReverse T)
  have hG (t : TimeInterval T) : (G t : ℝ → ℝ) =ᵐ[cellMeasure]
      pulledPrimal (l (timeReverse T t)) (d (timeReverse T t)) v e
        (physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)) g := hG₀ (timeReverse T t)
  have H := reverse_section_test_derivative φ hφ s hs l A x g rep hg G hG
  let k := B*‖G‖
  have hN : 0 ≤ ‖G‖ := (norm_nonneg (G ⟨0,le_rfl,T.property⟩)).trans (G.norm_coe_le_norm _)
  apply (uniform_test_limit (testFilter : Filter TestFamily)
    (fun S (t : TimeInterval T) => inner ℝ ((A.sectionPath S).path t.val) x)
    (fun t => inner ℝ (A.trace t) x) (fun t => A.weak t x) k (mul_nonneg hB hN) ?_).2
  filter_upwards [H] with S hS
  intro t u
  let P := A.sectionPath S
  let θ := projIcc 0 T.val T.property
  let Z := fun r => inner ℝ (P.path r) x
  let Y := fun r => inner ℝ (P.path r) (G (θ r))
  have D (r : ℝ) (hr : r ∈ Icc 0 T.val) : HasDerivWithinAt Z (Y r) (Icc 0 T.val) r := by
    change HasDerivWithinAt Z (inner ℝ (P.path r) (G (projIcc 0 T.val T.property r))) _ r
    rw [projIcc_of_mem T.property hr]; exact (hS ⟨r,hr⟩).hasDerivWithinAt
  have bound (r : ℝ) (hr : r ∈ Icc 0 T.val) : ‖Y r‖ ≤ k :=
    (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul (hP S ⟨r,hr⟩) (G.norm_coe_le_norm (θ r)) (norm_nonneg _) hB)
  simpa only [Real.norm_eq_abs,Subtype.dist_eq,Real.dist_eq,Z] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le D bound (convex_Icc 0 T.val) u.property t.property

end KS.Stability