import KS.Stability.Reverse.JointLocalJetStep
import KS.Stability.Reverse.JointLocalSixNesting
import KS.Stability.PhysicalSpace.ActualLocalJetStep
import KS.Stability.Localization.PastJetNesting

open Set
open scoped ContDiff

namespace KS.Stability

/-- The six derivative bounds on a true normalized past use six
nested unit ages and twelve spatial units. The constant is selected
before the solution and the past cylinder. -/
theorem reverse_joint_six_normalized_jets_of_actual_local_past :
    ∃ B ≥ 1, ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ r a b R : ℝ),
      0 < r → r^2 ≤ 1 → 0 < s+r^4*a →
      let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
      (∀ t ∈ Icc a b, ∀ y ∈ Icc (-R) R, |V t y| ≤ 1) →
      ∀ t ∈ Icc (a+6) b, ∀ y ∈ Icc (-R+12) (R-12),
        ∀ j ≤ 6, |iteratedDeriv j (V t) y| ≤ B := by
  obtain ⟨χ,hχ,hone,hzero,hχ₀⟩ := reverse_joint_local_six_cutoff
  have HC (i : Fin 6) :=
    reverse_joint_local_jet_step i.val (Nat.le_of_lt_succ i.isLt) χ hχ hone hzero hχ₀
  choose C hC₀ hC using HC
  let F := fun (n : ℕ) (D : ℝ) => if hn : n < 6 then C ⟨n,hn⟩*(1+D^2) else 0
  refine ⟨localJetCap F 6,one_le_localJetCap F 6,?_⟩
  intro φ hφ p s x₀ r a b R hr hr₁ hPos
  dsimp only
  intro hAmp
  let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
  have hStep (n : ℕ) (hn : n < 6) (D τ y : ℝ) (hD : 0 ≤ D)
      (hτ : a ≤ τ-1) (ht : τ ≤ b) (hy : Icc (y-2) (y+2) ⊆ Icc (-R) R)
      (hJet : ∀ u ∈ Icc (τ-1) τ, ∀ z ∈ Icc (y-2) (y+2),
        ∀ j ≤ n, |iteratedDeriv j (V u) z| ≤ D) :
      |iteratedDeriv (n+1) (V τ) y| ≤ F n D := by
    let s' := s+r^4*τ
    let x' := x₀+r*y+p*(r^4*τ)
    have hL : 0 < s'+r^4*(-1) := by
      dsimp [s']
      linarith only [hPos,mul_le_mul_of_nonneg_left hτ (by positivity : 0 ≤ r^4)]
    let η := (s'+r^4*(-1))/(2*r^4)
    have hη : 0 < η := div_pos hL (by positivity)
    have hP (v : ℝ) (hv : v ∈ Ioo (-1-η) 1) : 0 < s'+r^4*v := by
      have hηe : r^4*η = (s'+r^4*(-1))/2 := by
        dsimp [η]
        field_simp [hr.ne']
      have h := mul_lt_mul_of_pos_left hv.1 (by positivity : 0 < r^4)
      linarith only [h,hηe,hL]
    let V' := physicalKSNormalizedVelocity φ hφ p s' x' r
    have hshift (u z : ℝ) : V' u z = V (τ+u) (y+z) :=
      physicalKSNormalizedVelocity_recentering φ hφ p s x₀ r τ y u z
    have hshiftJ (u z : ℝ) (j : ℕ) :
        iteratedDeriv j (V' u) z = iteratedDeriv j (V (τ+u)) (y+z) :=
      physicalKSNormalizedVelocity_recentering_jet φ hφ p s x₀ r τ y u z j
    have hSub (u z : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) (hz : z ∈ Icc (-2 : ℝ) 2) :
        (τ+u) ∈ Icc (τ-1) τ ∧ (y+z) ∈ Icc (y-2) (y+2) :=
      ⟨⟨by linarith [hu.1],by linarith [hu.2]⟩,⟨by linarith [hz.1],by linarith [hz.2]⟩⟩
    have hA (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) (z : ℝ) (hz : z ∈ Icc (-2 : ℝ) 2) :
        |V' u z| ≤ 1 := by
      rw [hshift]
      obtain ⟨hu',hz'⟩ := hSub u z hu hz
      exact hAmp _ ⟨hτ.trans hu'.1,hu'.2.trans ht⟩ _ (hy hz')
    have hj (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) (z : ℝ) (hz : z ∈ Icc (-2 : ℝ) 2) (j : ℕ) (hj : j ≤ n) :
        |iteratedDeriv j (V' u) z| ≤ D := by
      rw [hshiftJ]
      obtain ⟨hu',hz'⟩ := hSub u z hu hz
      exact hJet _ hu' _ hz' j hj
    have H := hC ⟨n,hn⟩ φ hφ p s' x' r (t₀ := -1-η) (a := -1) (b := 0) (t₁ := 1)
      (by linarith) zero_lt_one hP (by norm_num) ⟨sq_nonneg _,hr₁⟩ hA D hD hj 0 (by norm_num)
    change |iteratedDeriv (n+1) (V' 0) 0| ≤ C ⟨n,hn⟩*(1+D^2) at H
    simpa only [hshiftJ,add_zero,F,dite_eq_left hn] using H
  exact reverse_joint_local_six_nesting V a b R F hAmp hStep


end KS.Stability
