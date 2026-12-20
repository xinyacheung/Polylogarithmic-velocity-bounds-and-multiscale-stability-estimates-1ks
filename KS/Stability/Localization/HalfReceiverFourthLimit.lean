import KS.Stability.Localization.HalfReceiverTransfer
open Set MeasureTheory SchwartzMap Filter
open scoped ENNReal NNReal Topology
namespace KS.Stability
/-- Strong fourth convergence on the genuine fixed kernel rectangle,
in the exact physical chart consumed by the Burgers entropy theorem. -/
theorem local_half_receiver_fourth_limit (a b : ℝ)
    (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n)) (p epoch x₀ r L : ℕ → ℝ) :
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let V := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n/2)
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    let σ := (volume.restrict (Ioc (2*a) (2*b))).prod (volume.restrict (Ioc (-1:ℝ) 1))
    ∀ w : ℝ × ℝ → ℝ,
      (∀ n,Integrable (fun z => (U n z.1 z.2-w z)^4) μ) →
      Tendsto (fun n => ∫ z,(U n z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) →
      let f := fun z : ℝ × ℝ => ((1/2)*z.1,(1/2)*z.2)
      (∀ n,Integrable (fun z => (V n z.1 z.2-w (f z))^4) σ) ∧
      Tendsto (fun n => ∫ z,(V n z.1 z.2-w (f z))^4 ∂σ) atTop (𝓝 0) := by
  intro U V μ σ w fee lim f
  let g := fun n (z : ℝ × ℝ) => (U n z.1 z.2-w z)^4
  let G := fun n (z : ℝ × ℝ) => (V n z.1 z.2-w (f z))^4
  have eq (n : ℕ) : G n=g n ∘ f := by
    funext z; dsimp only [G,g,U,V,Function.comp_apply]
    rw [(local_half_receiver_physical (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n) z.1 z.2).1]
  have pull (n : ℕ) : Integrable (G n) σ ∧ (∫ z,G n z ∂σ)=4*(∫ z,g n z ∂μ) := by
    rw [eq n]
    have Q := local_half_receiver_transfer a b (-(1/2)) (1/2) (g n) (fee n)
    norm_num only [show 2*(-(1/2):ℝ)= -1 by norm_num,show 2*(1/2:ℝ)=1 by norm_num] at Q
    exact Q
  refine ⟨fun n => (pull n).1,?_⟩
  have T := lim.const_mul 4
  rw [mul_zero] at T
  exact T.congr' (Eventually.of_forall fun n => (pull n).2.symm)
end KS.Stability