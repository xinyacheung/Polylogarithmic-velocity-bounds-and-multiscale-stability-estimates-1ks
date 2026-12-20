import KS.Stability.PhysicalSpace.NormalizedCutoff

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- Central entropy flux for a single fixed average m. -/
noncomputable def finiteProtectedHLEntropyFlux (u m : ℝ) : ℝ :=
  m*((u-m)^2/2)+(u-m)^3/3

/-- The complete dispersive/diffusive flux. The anti-diffusive term
is retained with its true coefficient, without comparing eta to sqrt nu. -/
noncomputable def finiteProtectedHLEntropyStress (u : ℝ → ℝ)
    (ν η m x : ℝ) : ℝ :=
  -ν*((u x-m)*iteratedDeriv 3 u x)+ν*(deriv u x*iteratedDeriv 2 u x)-
    η*((u x-m)*deriv u x)

theorem finiteProtectedHL_entropy_source {U : ℝ → ℝ → ℝ}
    {t x ν η m : ℝ} (hc : ContDiff ℝ 4 (U t))
    (hpde : HasDerivAt (fun s => U s x)
      (-ν*iteratedDeriv 4 (U t) x-η*iteratedDeriv 2 (U t) x-U t x*deriv (U t) x) t) :
    deriv (fun s => (U s x-m)^2/2) t+
      deriv (fun y => finiteProtectedHLEntropyFlux (U t y) m) x=
      -ν*(iteratedDeriv 2 (U t) x)^2+η*(deriv (U t) x)^2+
        deriv (finiteProtectedHLEntropyStress (U t) ν η m) x := by
  have hd (j : ℕ) (hj : j<4) :
      HasDerivAt (iteratedDeriv j (U t)) (iteratedDeriv (j+1) (U t) x) x := by
    have h := (hc.differentiable_iteratedDeriv j (by exact_mod_cast hj) x).hasDerivAt
    simpa only [iteratedDeriv_succ] using h
  have h₀ : HasDerivAt (U t) (deriv (U t) x) x :=
    (hc.differentiable (by norm_num) x).hasDerivAt
  have h₁ : HasDerivAt (deriv (U t)) (iteratedDeriv 2 (U t) x) x := by
    simpa only [iteratedDeriv_one] using hd 1 (by decide)
  have h₂ := hd 2 (by decide)
  have h₃ := hd 3 (by decide)
  have hv := h₀.sub_const m
  have htime := ((hpde.sub_const m).fun_pow 2).div_const (2 : ℝ)
  have hflux := (((hv.fun_pow 2).div_const (2 : ℝ)).const_mul m).fun_add
    ((hv.fun_pow 3).div_const (3 : ℝ))
  have hstress := (((hv.fun_mul h₃).const_mul (-ν)).fun_add
    ((h₁.fun_mul h₂).const_mul ν)).fun_sub ((hv.fun_mul h₁).const_mul η)
  have hflux' : deriv (fun y => finiteProtectedHLEntropyFlux (U t y) m) x=
      m*(2*(U t x-m)*deriv (U t) x/2)+
        3*(U t x-m)^2*deriv (U t) x/3 := by
    simpa only [finiteProtectedHLEntropyFlux,Pi.add_apply,Pi.pow_apply,
      Nat.cast_ofNat,Nat.reduceSub,pow_one] using hflux.deriv
  have hstress' : deriv (finiteProtectedHLEntropyStress (U t) ν η m) x=
      -ν*(deriv (U t) x*iteratedDeriv 3 (U t) x+
          (U t x-m)*iteratedDeriv 4 (U t) x)+
      ν*(iteratedDeriv 2 (U t) x*iteratedDeriv 2 (U t) x+
          deriv (U t) x*iteratedDeriv 3 (U t) x)-
      η*(deriv (U t) x*deriv (U t) x+(U t x-m)*iteratedDeriv 2 (U t) x) := by
    unfold finiteProtectedHLEntropyStress
    simpa only [] using hstress.deriv
  rw [htime.deriv,hflux',hstress']
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

/-- The source identity on the original actual normalized KS trajectory.
The coefficient r^2 is exact; it is not replaced by a smallness premise. -/
theorem physicalKS_finiteProtectedHL_normalized_entropy_source (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {p s x₀ r τ : ℝ}
    (ht : 0<s+r^4*τ) (x m : ℝ) :
    let U := physicalKSNormalizedVelocity φ hφ p s x₀ r
    deriv (fun z => (U z x-m)^2/2) τ+
      deriv (fun y => finiteProtectedHLEntropyFlux (U τ y) m) x=
      -(iteratedDeriv 2 (U τ) x)^2+r^2*(deriv (U τ) x)^2+
        deriv (finiteProtectedHLEntropyStress (U τ) 1 (r^2) m) x := by
  dsimp only
  have hP := hasDerivAt_physicalKSNormalizedVelocity_PDE φ hφ (p := p) (x₀ := x₀) ht x
  have hE := finiteProtectedHL_entropy_source
    (ν := 1) (η := r^2)
    (physicalKSNormalizedVelocity_space_smooth φ hφ (p := p) (x₀ := x₀) ht)
    (by simpa only [one_mul,neg_mul] using hP)
    (m := m)
  simpa only [one_mul,neg_mul] using hE


end KS.Stability
