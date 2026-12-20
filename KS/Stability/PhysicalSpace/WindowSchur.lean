import KS.Stability.Estimates.BlockSchur
import KS.Stability.PhysicalSpace.L2Blocks

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Function Topology
namespace KS.Stability

noncomputable def blockProjection (S : Set ℝ) (hs : MeasurableSet S) : L2 →L[ℝ] L2 :=
  let ψ := S.indicator (fun _ : ℝ => (1 : ℂ))
  let hψ := (memLp_top_const (μ := (volume : Measure ℝ)) (1 : ℂ)).indicator hs.nullMeasurableSet
  ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (hψ.toLp ψ)).restrictScalars ℝ

theorem block_projection_ae (S : Set ℝ) (hs : MeasurableSet S) (f : L2) :
    (blockProjection S hs f : ℝ → ℂ) =ᵐ[volume] S.indicator (f : ℝ → ℂ) := by
  let ψ := S.indicator (fun _ : ℝ => (1 : ℂ))
  let hψ := (memLp_top_const (μ := (volume : Measure ℝ)) (1 : ℂ)).indicator hs.nullMeasurableSet
  apply ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hψ.toLp ψ) f).trans
  filter_upwards [hψ.coeFn_toLp] with x hx
  change ((hψ.toLp ψ : ℝ → ℂ) x) * f x = _
  rw [hx]
  by_cases h : x ∈ S <;> simp [Set.indicator,h]

/-- Schur occupation for a real-line L² propagation on stationary physical
cells of any positive width. All intermediate-time bounds are taken before
the spatial sum; the row/column and propagation hypotheses are explicit. -/
theorem physical_window_schur {τ : Type*} [TopologicalSpace τ] [CompactSpace τ] [Nonempty τ]
    (o W : ℝ) (hW : 0 < W) (U : τ → L2 →L[ℝ] L2) (f : L2)
    (hu : Continuous (fun t => U t f)) (K : ℤ → ℤ → ℝ) (R C : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hK : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i (J : Finset ℤ), ∑ j ∈ J, K i j ≤ R)
    (hc : ∀ j (I : Finset ℤ), ∑ i ∈ I, K i j ≤ C)
    (hT : ∀ (i j : ℤ) t (g : L2), (∀ᵐ x ∂volume, x ∉ Ico (o+(j : ℝ)*W) (o+((j : ℝ)+1)*W) → g x=0) →
      ‖blockProjection (Ico (o+(i : ℝ)*W) (o+((i : ℝ)+1)*W)) measurableSet_Ico (U t g)‖ ≤ K i j*‖g‖) :
    (∑' i : ℤ, (⨆ t, ‖blockProjection (Ico (o+(i : ℝ)*W) (o+((i : ℝ)+1)*W))
      measurableSet_Ico (U t f)‖)^2) ≤ R*C*‖f‖^2 := by
  let S := fun j : ℤ => Ico (o+(j : ℝ)*W) (o+((j : ℝ)+1)*W)
  have he (j : ℤ) (x : ℝ) : x ∈ S j ↔ ⌊(x-o)/W⌋ = j := by
    rw [Int.floor_eq_iff,le_div_iff₀ hW,div_lt_iff₀ hW]
    change _ ≤ x ∧ x < _ ↔ _
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x h₁ h₂ => hij (((he i x).mp h₁).symm.trans ((he j x).mp h₂))
  have hcover : (⋃ j, S j) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_,(he _ x).mpr rfl⟩
  obtain ⟨g,hg,hgSum,hgMass⟩ := physical_L2_blocks S (fun _ => measurableSet_Ico) hd hcover f
  let T := fun i t => (blockProjection (S i) measurableSet_Ico).comp (U t)
  have H := (schur_window_occupation T g f hgSum hgMass.summable
    (fun i => ((blockProjection (S i) measurableSet_Ico).continuous.comp hu).norm)
    K R C hR hC hK hr hc (fun i j t => hT i j t _ (by
      filter_upwards [hg j] with x hx
      exact fun h => hx.trans (Set.indicator_of_notMem h _)))).2
  rw [hgMass.tsum_eq] at H
  exact H

end KS.Stability
