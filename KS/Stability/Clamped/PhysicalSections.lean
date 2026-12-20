import KS.Stability.Clamped.GalerkinEvolution
import KS.Stability.Clamped.PhysicalMatrix
open Set MeasureTheory
open scoped NNReal ContDiff
namespace KS.Stability
variable {T : ℝ≥0} {n : ℕ}

noncomputable def galerkinMatrix (a : Fin n → Fin n → C(TimeInterval T,ℝ)) :
    C(TimeInterval T,(Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := by
  let B := fun i j : Fin n => (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (Pi.single i (1 : ℝ) : Fin n → ℝ)
  exact ⟨fun t => ∑ i, ∑ j, a i j t • B i j, continuous_finsetSum _ (fun i _ =>
    continuous_finsetSum _ (fun j _ => (a i j).continuous.smul continuous_const))⟩

theorem galerkinMatrix_apply (a : Fin n → Fin n → C(TimeInterval T,ℝ))
    (t : TimeInterval T) (x : Fin n → ℝ) (i : Fin n) :
    galerkinMatrix a t x i = ∑ j, a i j t*x j := by
  classical
  simp [galerkinMatrix,Finset.sum_apply,Pi.single_apply,smul_eq_mul]

theorem physical_clamped_finite_evolution (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t, 0 < d t)
    (v e : ℝ) (b : Fin n → ℝ → ℝ) (hb : ∀ j, ContDiff ℝ 2 (b j)) (c : Fin n → ℝ) :
    let U := pulledPhysicalSlope φ hφ s hs l d
    let a := fun i j => clampedEntry d hd U v e (b j) (b i) (hb j) (hb i)
    ∃ X : ℝ → Fin n → ℝ, X 0 = c ∧ ∀ t : TimeInterval T, ∀ i,
      HasDerivAt (fun r => X r i) (∑ j, a i j t * X t.val j) t.val := by
  intro U a
  obtain ⟨X,h0,h⟩ := galerkin_evolution (galerkinMatrix a) c
  refine ⟨X,h0,fun t i => ?_⟩
  rw [← galerkinMatrix_apply a t (X t.val) i]
  exact ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t.val (h t))

end KS.Stability
