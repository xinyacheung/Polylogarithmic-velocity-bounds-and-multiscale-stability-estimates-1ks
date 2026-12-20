import KS.Stability.Localization.LateBoxMasses
open Filter Set
namespace KS.Stability
/-- Uniform large-radius/small-antidiffusion thresholds from the
subsequential bound at each fixed receiving radius. The test center,
solution and time may vary with the element of the failure sequence. -/
theorem local_terminal_uniform_threshold {ι : Type*}
    (radius fee : ι → ℝ) (mass : ℝ → ι → ℝ) (ok : ι → Prop) (C : ℝ) (hC : 1≤C)
    (close : ∀ l : ℝ, 0<l → l≤1 → ∀ seq : ℕ → ι,
      (∀ n : ℕ,ok (seq n)) → (∀ n : ℕ,(n:ℝ)≤radius (seq n)) →
      (∀ n : ℕ,fee (seq n)≤1/((n:ℝ)+1)) →
      ∃ sub : ℕ → ℕ,StrictMono sub ∧ ∀ᶠ n in atTop,mass l (seq (sub n))≤C*l) :
    ∃ c : ℝ,0<c ∧ ∀ θ : ℝ,0<θ → θ≤1 →
      ∃ B ε : ℝ,1≤B ∧ 0<ε ∧ ∀ i,ok i → B≤radius i → fee i≤ε → mass (c*θ) i≤θ := by
  let c := (2*C)⁻¹
  have hc : 0<c := inv_pos.mpr (by linarith)
  have pay : C*c=1/2 := by dsimp [c]; field_simp [show C≠0 by linarith]
  refine ⟨c,hc,?_⟩
  intro θ hθ hθ₁
  have small : c*θ≤1 := by
    have hc₁ : c≤1 := (inv_le_one₀ (by linarith : 0<2*C)).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right hc₁ hθ.le).trans (by simpa using hθ₁)
  by_contra fail
  push Not at fail
  have bad (n : ℕ) := fail ((n:ℝ)+1) (1/((n:ℝ)+1)) (by linarith only [Nat.cast_nonneg (α:=ℝ) n] : 1≤(n:ℝ)+1) (by positivity)
  choose seq facts using bad
  obtain ⟨sub,_,bounds⟩ := close (c*θ) (mul_pos hc hθ) small seq (fun n => (facts n).1)
    (fun n => by linarith only [(facts n).2.1]) (fun n => (facts n).2.2.1)
  obtain ⟨n,hn⟩ := bounds.exists
  rw [←mul_assoc,pay] at hn
  linarith only [hn,(facts (sub n)).2.2.2,hθ]
end KS.Stability

