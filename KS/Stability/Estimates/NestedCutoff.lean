import KS.Stability.PhysicalSpace.ConjugationForm

open Set Filter MeasureTheory

namespace KS.Stability

/-- The Galilean cutoff time derivative must be combined with transport
before estimating its cost on the lateral shell. -/
theorem translated_cutoff_material (χ : ℝ → ℝ) (hχ : Differentiable ℝ χ)
    (x t x₀ t₀ p U : ℝ) :
    let ψ := fun s y => χ (y-(x₀+p*(s-t₀)))
    deriv (fun s => ψ s x) t + U*deriv (ψ t) x = (U-p)*deriv χ (x-(x₀+p*(t-t₀))) := by
  dsimp only
  have ht := (hasDerivAt_const t x).sub
    ((hasDerivAt_const t x₀).add (((hasDerivAt_id t).sub_const t₀).const_mul p))
  have hx := (hasDerivAt_id x).sub_const (x₀+p*(t-t₀))
  have H := ((hχ _).hasDerivAt.comp t ht).deriv
  have K := ((hχ _).hasDerivAt.comp x hx).deriv
  simp only [Function.comp_def,Pi.sub_def,Pi.add_def,id_eq,zero_add,mul_one,zero_sub] at H K
  rw [H,K]
  ring

/-- The first-linear complex form commutator on a common ancestor shell.
The common material coefficient cancels, including its sign. -/
theorem nested_cutoff_commutator
    (F F₁ F₂ G G₁ G₂ : ℂ) (A A₁ U M χ χ₁ χ₂ χt : ℝ) :
    let dp := fun (f p : ℂ) => p+(A : ℂ)*f
    let dm := fun (g p : ℂ) => p-(A : ℂ)*g
    let dp₂ := fun (f p d : ℂ) => d+2*(A : ℂ)*p+((A₁ : ℂ)+(A : ℂ)^2)*f
    let dm₂ := fun (g p d : ℂ) => d-2*(A : ℂ)*p+((A : ℂ)^2-(A₁ : ℂ))*g
    let form := fun f p d g q e => -dp₂ f p d*star (dm₂ g q e)+dp f p*star (dm g q)-
      (U : ℂ)*p*star g-(M : ℂ)*f*star g
    form F F₁ F₂ ((χ : ℂ)*G) ((χ₁ : ℂ)*G+(χ : ℂ)*G₁)
      ((χ₂ : ℂ)*G+2*(χ₁ : ℂ)*G₁+(χ : ℂ)*G₂) -
      form ((χ : ℂ)*F) ((χ₁ : ℂ)*F+(χ : ℂ)*F₁)
        ((χ₂ : ℂ)*F+2*(χ₁ : ℂ)*F₁+(χ : ℂ)*F₂) G G₁ G₂ + (χt : ℂ)*F*star G =
      -dp₂ F F₁ F₂*star (2*(χ₁ : ℂ)*dm G G₁+(χ₂ : ℂ)*G) +
      (2*(χ₁ : ℂ)*dp F F₁+(χ₂ : ℂ)*F)*star (dm₂ G G₁ G₂) +
      (χ₁ : ℂ)*dp F F₁*star G-F*star ((χ₁ : ℂ)*dm G G₁)+
      ((χt : ℂ)+(U : ℂ)*(χ₁ : ℂ))*F*star G := by
  dsimp only
  simp only [star_add,star_sub,star_mul',star_pow,star_ofNat,Complex.star_def,Complex.conj_ofReal]
  ring

end KS.Stability
