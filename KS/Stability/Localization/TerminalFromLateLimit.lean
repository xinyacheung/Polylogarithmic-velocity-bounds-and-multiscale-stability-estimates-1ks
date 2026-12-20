import KS.Stability.Localization.TerminalSubscale
import KS.Stability.Localization.TerminalSubboxError
open Set MeasureTheory SchwartzMap Filter
open scoped Topology
namespace KS.Stability
/-- Fixed late subbox of an actual sequence. Its terminal radius and its
constant depend only on the common limit bound and the chosen target.
The convergence hypothesis concerns space-time fourth error exclusively. -/
theorem local_terminal_from_late_limit :
    ∃ C : ℝ, 1≤C ∧ ∀ (M l : ℝ),0≤M → 0<l →
    ∀ (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
      (p epoch x₀ r L c : ℕ → ℝ) (w : ℕ → ℝ → ℝ → ℝ),
    (∀ᶠ n in atTop,1≤l*L n ∧ (∀ s∈Icc (-1:ℝ) 0,0<epoch n+(r n)^4*((l*L n)*s)) ∧
      ((r n)^2/(l*L n))^2≤4*((l*L n)^3)⁻¹) →
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let μ := (volume.restrict (Ioc (-1:ℝ) 0)).prod (volume.restrict (Ioc (-1:ℝ) 1))
    (∀ n,∀ᵐ z ∂μ,|w n (l*z.1) (l*z.2)|≤M) →
    (∀ n,Integrable (fun z : ℝ × ℝ => |U n (l*z.1) (c n+l*z.2)-w n (l*z.1) (l*z.2)|^4) μ) →
    Tendsto (fun n => ∫ s in -l..0,∫ x in -l..l,|U n s (c n+x)-w n s x|^4) atTop (𝓝 0) →
    ∀ᶠ n in atTop,(∫ x in c n-l/2..c n+l/2,(U n 0 x)^2)≤C*(1+M^4)*l := by
  obtain ⟨C,hC,rule⟩ := local_terminal_subscale
  refine ⟨C,hC,?_⟩
  intro M l hm hl φ realφ p epoch x₀ r L c w fees U μ bound integrable conv
  let e := fun (n : ℕ) (s x : ℝ) => |U n s (c n+x)-w n s x|^4
  have E := local_terminal_subbox_error l 0 hl e (by simpa only [zero_sub,zero_add,e] using conv)
    (by simpa only [zero_add,e] using integrable)
  simp only [zero_add,e] at E
  filter_upwards [fees,E] with n fee err
  exact rule (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n) (c n) l M hl fee.1 hm fee.2.1 fee.2.2
    (fun z => w n (l*z.1) (l*z.2)) (bound n) (integrable n) err
end KS.Stability
