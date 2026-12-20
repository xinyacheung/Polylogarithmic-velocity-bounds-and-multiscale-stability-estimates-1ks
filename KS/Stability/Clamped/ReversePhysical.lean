import KS.Stability.Clamped.ReverseFinite
open Set MeasureTheory
open scoped NNReal ContDiff Topology BigOperators
namespace KS.Stability
variable {T : ℝ≥0} {n : ℕ}

theorem reverse_physical_section_coercivity
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (v e : ℝ) (b : Fin n → ℝ → ℝ) (hb : ∀ j, ContDiff ℝ 2 (b j))
    (h₀ : ∀ j, b j 0 = 0) (h₁ : ∀ j, b j 1 = 0)
    (hGram : ∀ i j, (∫ y in (0:ℝ)..1, b j y * b i y) = if i = j then 1 else 0)
    (M : ℝ) (t : TimeInterval T)
    (hM : ∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y) ≤ M)
    (c : Fin n → ℝ) :
    let U := pulledPhysicalSlope φ hφ s hs l d
    let a := fun i j => clampedEntry d hd U v e (b j) (b i) (hb j) (hb i)
    2 * (∑ i, c i * ∑ j, a j i t * c j) +
      (d t)⁻¹^4 * (∫ y in (0:ℝ)..1, (∑ i, c i * iteratedDeriv 2 (b i) y)^2) ≤
        (1+M) * ∑ i, (c i)^2 := by
  intro U a
  let F := fun y => ∑ i, c i * b i y
  have H := physical_section_energy φ hφ s hs l d hd v e b hb h₀ h₁ t c M hM
  have hF : ContDiff ℝ 2 F := by dsimp [F]; fun_prop (disch := assumption)
  have jets (y : ℝ) : iteratedDeriv 2 F y = ∑ i, c i * iteratedDeriv 2 (b i) y := by
    let z := fun i y => c i * b i y
    have hz i : ContDiff ℝ 2 (z i) := contDiff_const.mul (hb i)
    change iteratedDeriv 2 (fun u => ∑ i, z i u) y = _
    rw [iteratedDeriv_fun_sum (fun i _ => (hz i).contDiffAt)]
    exact Finset.sum_congr rfl (fun i _ => iteratedDeriv_const_mul_field (n := 2) (x := y) _ _)
  change (∑ i, c i * ∑ j, a i j t * c j) ≤
    ∫ y in (0:ℝ)..1, (1+M)/2 * (F y)^2 - (d t)⁻¹^4/2 * (iteratedDeriv 2 F y)^2 at H
  rw [intervalIntegral.integral_sub
      (f := fun y => (1+M)/2 * (F y)^2)
      (g := fun y => (d t)⁻¹^4/2 * (iteratedDeriv 2 F y)^2)
      ((continuous_const.mul (hF.continuous.pow 2)).intervalIntegrable ..)
      ((continuous_const.mul ((hF.continuous_iteratedDeriv' 2).pow 2)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at H
  simp_rw [jets] at H
  rw [show (∫ y in (0:ℝ)..1, (F y)^2) = ∑ i, (c i)^2 from
    orthogonal_section_mass b (fun i => (hb i).continuous) hGram c] at H
  have ht := section_transpose_pair (fun i j => a i j t) c c
  have ht' : (∑ i, c i * ∑ j, a i j t * c j) = ∑ i, c i * ∑ j, a j i t * c j := by
    simpa only [mul_comm] using ht
  rw [← ht']
  linarith only [H]


/-- Age runs forward from the physical terminal time. Coefficients are the
transpose of the original physical matrix, evaluated at the reflected time. -/
theorem physical_reverse_galerkin_uniform_energy
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (v e : ℝ) (b : Fin n → ℝ → ℝ) (hb : ∀ j, ContDiff ℝ 2 (b j))
    (h₀ : ∀ j, b j 0 = 0) (h₁ : ∀ j, b j 1 = 0)
    (hGram : ∀ i j, (∫ y in (0:ℝ)..1, b j y * b i y) = if i = j then 1 else 0)
    (M : ℝ) (hM : ∀ t : TimeInterval T, ∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y) ≤ M)
    (g : Fin n → ℝ) :
    let U := pulledPhysicalSlope φ hφ s hs l d
    let a := fun i j => clampedEntry d hd U v e (b j) (b i) (hb j) (hb i)
    let rev := timeReverse T
    ∃ X : ℝ → Fin n → ℝ, X 0 = g ∧
      (∀ t : TimeInterval T, ∀ i,
        HasDerivAt (fun r => X r i) (∑ j, a j i (rev t) * X t.val j) t.val) ∧
      ∀ t : TimeInterval T,
        Real.exp (-(1+M)*t.val) * (∑ i, (X t.val i)^2) +
          (∫ r in (0:ℝ)..t.val, Real.exp (-(1+M)*r) *
            ((d (rev (projIcc 0 T.val T.property r)))⁻¹^4 *
              ∫ y in (0:ℝ)..1,
                (∑ i, X (projIcc 0 T.val T.property r).val i * iteratedDeriv 2 (b i) y)^2)) ≤
          ∑ i, (g i)^2 := by
  intro U a rev
  let ar := fun i j => (a j i).comp rev
  obtain ⟨X, h0, h⟩ := galerkin_evolution (galerkinMatrix ar) g
  have hX (t : TimeInterval T) (i : Fin n) :
      HasDerivAt (fun r => X r i) (∑ j, ar i j t * X t.val j) t.val := by
    rw [← galerkinMatrix_apply ar t (X t.val) i]
    exact (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t.val (h t)
  have hQ (t : TimeInterval T) (c : Fin n → ℝ) :
      2 * (∑ i, c i * ∑ j, ar i j t * c j) +
        (d (rev t))⁻¹^4 * (∫ y in (0:ℝ)..1, (∑ i, c i * iteratedDeriv 2 (b i) y)^2) ≤
          (1+M) * ∑ i, (c i)^2 :=
    reverse_physical_section_coercivity φ hφ s hs l d hd v e b hb h₀ h₁ hGram M (rev t) (hM _) c
  have he := reverse_section_integrated (d.comp rev) (fun t => hd (rev t))
    ar b hb (1+M) hQ X hX
  refine ⟨X, h0, hX, fun t => ?_⟩
  have H := he t
  rw [h0] at H
  exact H

end KS.Stability
