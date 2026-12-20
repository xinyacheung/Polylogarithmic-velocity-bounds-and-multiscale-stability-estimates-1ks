import KS.Stability.Clamped.QuadraticAssembly
import KS.Stability.Clamped.SliceEnergy
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative
open Set MeasureTheory
open scoped NNReal ContDiff
namespace KS.Stability
variable {n : ℕ} {T : ℝ≥0}

theorem physical_section_energy (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t, 0 < d t)
    (v e : ℝ) (b : Fin n → ℝ → ℝ) (hb : ∀ j, ContDiff ℝ 2 (b j))
    (h₀ : ∀ j,b j 0=0) (h₁ : ∀ j,b j 1=0) (t : TimeInterval T) (c : Fin n → ℝ)
    (M : ℝ) (hM : ∀ y ∈ Icc (0:ℝ) 1, deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y) ≤ M) :
    let U := pulledPhysicalSlope φ hφ s hs l d
    let a := fun i j => clampedEntry d hd U v e (b j) (b i) (hb j) (hb i)
    let F := fun y => ∑ i,c i*b i y
    (∑ i,c i*∑ j,a i j t*c j) ≤ ∫ y in (0:ℝ)..1,
      (1+M)/2*(F y)^2-(d t)⁻¹^4/2*(iteratedDeriv 2 F y)^2 := by
  intro U a F
  let k := (d t)⁻¹^2
  let B := fun y => (v+e*y-U (t,y))/d t
  let p := fun i j y => -k^2*iteratedDeriv 2 (b j) y*iteratedDeriv 2 (b i) y +
    k*deriv (b j) y*deriv (b i) y + (B y*deriv (b j) y+e/(2*d t)*b j y)*b i y
  have hcB : Continuous B := ((continuous_const.add (continuous_const.mul continuous_id)).sub
    (U.continuous.comp (continuous_const.prodMk continuous_id))).div_const _
  have hp (i j) : Continuous (p i j) := by
    have H (i : Fin n) := (hb i).continuous_iteratedDeriv' 2
    have D (i : Fin n) := (hb i).continuous_deriv (by decide)
    have C (i : Fin n) := (hb i).continuous
    dsimp only [p]; fun_prop
  have hk : k^2=(d t)⁻¹^4 := by dsimp [k]; ring
  have he (i j) : a i j t = ∫ y in (0:ℝ)..1,p i j y := by
    dsimp only [a,clampedEntry,ContinuousMap.coe_mk,p]; rw [hk]
  simp_rw [he]
  rw [clamped_double_sum c p hp]
  have hF : ContDiff ℝ 2 F := by dsimp only [F]; fun_prop (disch := assumption)
  have jets (m : ℕ) (hm : m ≤ 2) (y : ℝ) :
      iteratedDeriv m F y = ∑ i,c i*iteratedDeriv m (b i) y := by
    let z := fun i y => c i*b i y
    have hz (i : Fin n) : ContDiff ℝ m (z i) := contDiff_const.mul ((hb i).of_le (by exact_mod_cast hm))
    change iteratedDeriv m (fun u => ∑ i,z i u) y = _
    rw [iteratedDeriv_fun_sum (fun i _ => (hz i).contDiffAt)]
    exact Finset.sum_congr rfl (fun i _ => iteratedDeriv_const_mul_field (n := m) (x := y) (c i) (b i))
  have hu := (physicalKSHeightSlope_space_contDiff_four φ hφ (add_pos_of_pos_of_nonneg hs t.property.1)).of_le (show (1:ℕ∞ω) ≤ 4 by decide)
  have H := clamped_slice_energy (l t) (d t) v e M (hd t) _ F hu hF
    (by simp [F,h₀]) (by simp [F,h₁]) hM
  change (∫ y in (0:ℝ)..1,-k^2*(iteratedDeriv 2 F y)^2+k*(deriv F y)^2+
    (B y*deriv F y+e/(2*d t)*F y)*F y) ≤ _ at H
  rw [hk] at H
  refine le_trans (le_of_eq (intervalIntegral.integral_congr (fun y _ => ?_))) H
  have h1 := jets 1 (by decide) y
  simp only [iteratedDeriv_one] at h1
  rw [← hk,h1,jets 2 (by decide)]
  exact clamped_sum_density k (B y) (e/(2*d t)) c (fun i => b i y)
    (fun i => deriv (b i) y) (fun i => iteratedDeriv 2 (b i) y)

end KS.Stability