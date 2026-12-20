import KS.Stability.PhysicalSpace.GalileanFrame

open scoped ContDiff

namespace KS.Stability

/-- Natural scaling of the real Galilean velocity. The original
physical window is obtained by the affine change (t=s+r^4τ). -/
noncomputable def physicalKSNormalizedVelocity (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ r τ x : ℝ) : ℝ :=
  r^3*physicalKSGalileanVelocity φ hφ p s (s+r^4*τ) (x₀+r*x)

theorem physicalKS_galileanVelocity_space_smooth (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 4 (physicalKSGalileanVelocity φ hφ p s t) := by
  unfold physicalKSGalileanVelocity
  exact ((physicalKSHeightSlope_space_contDiff_four φ hφ ht).comp (by fun_prop)).sub contDiff_const

theorem physicalKSNormalizedVelocity_space_smooth (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {p s x₀ r τ : ℝ} (ht : 0 < s+r^4*τ) :
    ContDiff ℝ 4 (physicalKSNormalizedVelocity φ hφ p s x₀ r τ) := by
  unfold physicalKSNormalizedVelocity
  exact contDiff_const.mul
    ((physicalKS_galileanVelocity_space_smooth φ hφ p s ht).comp (by fun_prop))

/-- The normalized background is still the actual solution. Only the
known linear coefficient changes, and it is (r^2), with no estimate
that would require the original global amplitude. -/
theorem hasDerivAt_physicalKSNormalizedVelocity_PDE (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {p s x₀ r τ : ℝ} (ht : 0 < s+r^4*τ) (x : ℝ) :
    let v := physicalKSNormalizedVelocity φ hφ p s x₀ r τ
    HasDerivAt (fun z => physicalKSNormalizedVelocity φ hφ p s x₀ r z x)
      (-(iteratedDeriv 4 v x)-r^2*iteratedDeriv 2 v x-v x*deriv v x) τ := by
  dsimp only
  let t := s+r^4*τ
  let y := x₀+r*x
  let V := physicalKSGalileanVelocity φ hφ p s t
  let W := physicalKSNormalizedVelocity φ hφ p s x₀ r τ
  have hc : ContDiff ℝ 4 V := physicalKS_galileanVelocity_space_smooth φ hφ p s ht
  have hd (j : ℕ) (hj : j ≤ 4) :
      iteratedDeriv j W x = r^3*r^j*iteratedDeriv j V y := by
    change iteratedDeriv j (fun z => r^3*V (x₀+r*z)) x = _
    have hc' : ContDiff ℝ j (fun z : ℝ => V (x₀+z)) :=
      (hc.of_le (show (j : ℕ∞ω) ≤ 4 by exact_mod_cast hj)).comp (by fun_prop)
    have H := congrFun (iteratedDeriv_comp_const_mul hc' r) x
    rw [iteratedDeriv_const_mul_field (r^3) (fun z => V (x₀+r*z)),H,iteratedDeriv_comp_const_add]
    ring
  have htmap : HasDerivAt (fun z : ℝ => s+r^4*z) (r^4) τ := by
    simpa only [id,mul_one] using ((hasDerivAt_id τ).const_mul (r^4)).const_add s
  have H := ((hasDerivAt_physicalKSGalileanVelocity_PDE φ hφ p s ht y).comp τ htmap).const_mul (r^3)
  change HasDerivAt (fun z => physicalKSNormalizedVelocity φ hφ p s x₀ r z x)
     (r^3*((-(iteratedDeriv 4 V y)-iteratedDeriv 2 V y-V y*deriv V y)*(r^4))) τ at H
  apply H.congr_deriv
  change _ = -(iteratedDeriv 4 W x)-r^2*iteratedDeriv 2 W x-W x*deriv W x
  rw [←iteratedDeriv_one (f := W),hd 4 (by decide),hd 2 (by decide),hd 1 (by decide),iteratedDeriv_one]
  change _ = -(r^3*r^4*iteratedDeriv 4 V y)-r^2*(r^3*r^2*iteratedDeriv 2 V y)-
    (r^3*V y)*(r^3*r^1*deriv V y)
  ring

/-- The actual normalized tube admits the conservative cutoff with all
shell terms in divergence form. In particular no derivative of the
background must be estimated on the shell before using the kernel. -/
theorem physicalKSNormalizedVelocity_cutoff (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {p s x₀ r τ : ℝ} (ht : 0 < s+r^4*τ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ) (x : ℝ) :
    let v := physicalKSNormalizedVelocity φ hφ p s x₀ r τ
    let V := χ*v
    HasDerivAt (fun z => χ x*physicalKSNormalizedVelocity φ hφ p s x₀ r z x)
      (-(iteratedDeriv 4 V x)-r^2*iteratedDeriv 2 V x-
        deriv (fun y => χ y*(v y)^2/2) x+
        4*iteratedDeriv 3 (deriv χ*v) x-
        6*iteratedDeriv 2 (iteratedDeriv 2 χ*v) x+
        4*deriv (iteratedDeriv 3 χ*v) x-(iteratedDeriv 4 χ x)*v x+
        r^2*(2*deriv (deriv χ*v) x-(iteratedDeriv 2 χ x)*v x)+
        deriv χ x*(v x)^2/2) τ := by
  dsimp only
  let v := physicalKSNormalizedVelocity φ hφ p s x₀ r τ
  have hv : ContDiff ℝ 4 v := physicalKSNormalizedVelocity_space_smooth φ hφ ht
  have hv₁ := (hv.differentiable (by norm_num) x).hasDerivAt
  have hχ₁ := (hχ.differentiable (by norm_num) x).hasDerivAt
  have hF : deriv (fun y => χ y*(v y)^2/2) x =
      deriv χ x*(v x)^2/2+χ x*v x*deriv v x := by
    have d := ((hχ₁.mul (hv₁.pow 2)).div_const (2 : ℝ)).deriv
    change deriv (fun y => χ y*(v y)^2/2) x = _ at d
    rw [d]
    simp only [Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    ring
  have hC : iteratedDeriv 2 (χ*v) x-χ x*iteratedDeriv 2 v x =
      2*deriv (deriv χ*v) x-(iteratedDeriv 2 χ x)*v x := by
    have hχd : ContDiff ℝ 3 (deriv χ) := hχ.deriv'
    have hd := ((hχd.differentiable (by norm_num) x).hasDerivAt.mul hv₁).deriv
    rw [hd,iteratedDeriv_mul
      (hχ.of_le (by norm_num : ((2 : ℕ) : ℕ∞ω) ≤ 4)).contDiffAt
      (hv.of_le (by norm_num : ((2 : ℕ) : ℕ∞ω) ≤ 4)).contDiffAt]
    norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,
      show (2 : ℕ) = 1+1 by decide,iteratedDeriv_succ]
    ring
  have hC' := congrArg (fun z : ℝ => r^2*z) hC
  have hQ := quartic_cutoff_divergence_identity χ v hχ hv x
  have hP₀ : HasDerivAt (fun z => physicalKSNormalizedVelocity φ hφ p s x₀ r z x)
      (-(iteratedDeriv 4 v x)-r^2*iteratedDeriv 2 v x-v x*deriv v x) τ :=
    hasDerivAt_physicalKSNormalizedVelocity_PDE φ hφ ht x
  have hP := hP₀.const_mul (χ x)
  apply hP.congr_deriv
  rw [hF]
  dsimp only [v] at hQ hC hC' ⊢
  nlinarith only [hQ,hC,hC']


end KS.Stability
