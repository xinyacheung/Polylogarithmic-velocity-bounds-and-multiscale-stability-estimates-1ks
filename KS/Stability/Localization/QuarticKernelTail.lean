import KS.Stability.Estimates.NaturalQuarticAllOrders

open Set MeasureTheory
open scoped FourierTransform

namespace KS.Stability

/-- Uniform inverse Fourier decay of arbitrary order. The estimate
includes zero and is valid for all short-time normalized coefficients. -/
theorem naturalQuartic_inverseFourier_decay (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      (1+|x|^n)*‖𝓕⁻ (naturalQuarticAngularMultiplier j b) x‖ ≤ C := by
  choose L hL H using fun m => naturalQuartic_frequency_all_orders_L1 j m
  have hL₀ := hL 0
  have hLn := hL n
  refine ⟨L 0+((2*Real.pi)^n)⁻¹*L n,by positivity,?_⟩
  intro b hb x
  let g := naturalQuarticAngularMultiplier j b
  have hc : ContDiff ℝ n g := by
    have H₀ : ContDiff ℝ n (fun x : ℝ => Real.exp (-(x^4)+b*x^2)) := by fun_prop
    have H₁ : ContDiff ℝ n (fun x : ℝ => ((x : ℂ)*Complex.I)^j) :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).pow j
    exact H₁.mul (Complex.ofRealCLM.contDiff.comp H₀)
  have HI (m : ℕ) (_ : m ≤ n) : Integrable (iteratedDeriv m g) := (H m b hb).1
  change (1+|x|^n)*‖𝓕⁻ g x‖ ≤ _
  rw [Real.fourierInv_eq_fourier_neg]
  have h := Real.one_add_pow_mul_norm_fourier_le hc HI (-x)
  rw [abs_neg] at h
  exact h.trans (add_le_add (by simpa only [iteratedDeriv_zero] using (H 0 b hb).2)
    (mul_le_mul_of_nonneg_left (H n b hb).2 (by positivity)))

/-- The actual quartic symbol, in the physical Fourier convention, with
a bounded normalized second-order coefficient. -/
noncomputable def localQuarticMultiplier (j : ℕ) (ε τ ξ : ℝ) : ℂ :=
  ((((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)^j *
    (Real.exp (-τ*((2*Real.pi*ξ)^4-ε*(2*Real.pi*ξ)^2)) : ℂ))

/-- The exact space dilation of the real PDE kernel, including its
Jacobian. This covers the local Galilean rescaling with ε≤1. -/
theorem localQuartic_kernel_scale (j : ℕ) (ε τ x : ℝ) (hτ : 0 < τ) :
    let r := τ^(1/4 : ℝ)
    let a := 2*Real.pi*r
    𝓕⁻ (localQuarticMultiplier j ε τ) x =
      ((r⁻¹ : ℝ) : ℂ)^j*(a⁻¹ • 𝓕⁻ (naturalQuarticAngularMultiplier j (ε*r^2)) (x/a)) := by
  dsimp only
  let r := τ^(1/4 : ℝ)
  let a := 2*Real.pi*r
  let g := naturalQuarticAngularMultiplier j (ε*r^2)
  have hr : 0 < r := Real.rpow_pos_of_pos hτ _
  have ha : 0 < a := by dsimp [a]; positivity
  have hr₄ : r^4 = τ := by
    simpa [r,one_div] using Real.rpow_inv_natCast_pow hτ.le (show (4 : ℕ) ≠ 0 by decide)
  have hmult : localQuarticMultiplier j ε τ = fun ξ => ((r⁻¹ : ℝ) : ℂ)^j*g (a*ξ) := by
    funext ξ
    have hscale : r⁻¹*(a*ξ) = 2*Real.pi*ξ := by dsimp [a]; field_simp [hr.ne']
    have hexp : -τ*((2*Real.pi*ξ)^4-ε*(2*Real.pi*ξ)^2) =
        -(a*ξ)^4+ε*r^2*(a*ξ)^2 := by rw [←hr₄]; dsimp [a]; ring
    unfold localQuarticMultiplier g
    rw [hexp,naturalQuarticAngularMultiplier,← mul_assoc,←mul_pow]
    congr 2
    rw [←mul_assoc,← Complex.ofReal_mul,hscale]
  change 𝓕⁻ (localQuarticMultiplier j ε τ) x = ((r⁻¹ : ℝ) : ℂ)^j*(a⁻¹ • 𝓕⁻ g (x/a))
  rw [hmult]
  calc
    _ = ((r⁻¹ : ℝ) : ℂ)^j*𝓕⁻ (fun ξ => g (a*ξ)) x := by
      rw [Real.fourierInv_eq',Real.fourierInv_eq',←integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro ξ
      simp only [smul_eq_mul]
      ring
    _ = _ := by rw [inverseFourier_positive_dilation g ha]

/-- At positive distance δ from a shell the localized evolution kernel
is bounded uniformly through zero lag whenever n≥j+1. The factor
r^(n-j-1) in this estimate is retained for later integration in time. -/
theorem localQuartic_kernel_off_diagonal (j n : ℕ) (hjn : j+1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ δ > 0, ∀ x : ℝ, δ ≤ |x| →
      ‖𝓕⁻ (localQuarticMultiplier j ε τ) x‖ ≤
        C*(τ^(1/4 : ℝ))^(n-j-1)/δ^n := by
  obtain ⟨B,hB,H⟩ := naturalQuartic_inverseFourier_decay j n
  let C := (2*Real.pi)^n/(2*Real.pi)*B
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ε hε τ hτ δ hδ x hx
  let r := τ^(1/4 : ℝ)
  let a := 2*Real.pi*r
  let g := naturalQuarticAngularMultiplier j (ε*r^2)
  have hr : 0 < r := Real.rpow_pos_of_pos hτ.1 _
  have hra : r ≤ 1 := Real.rpow_le_one hτ.1.le hτ.2 (by norm_num)
  have ha : 0 < a := by dsimp [a]; positivity
  have hεr : ε*r^2 ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hε.1 (sq_nonneg _), by
    have hR : r^2 ≤ 1 := by simpa using pow_le_pow_left₀ hr.le hra 2
    simpa using mul_le_mul hε.2 hR (sq_nonneg r) zero_le_one⟩
  have hb := H (ε*r^2) hεr (x/a)
  have hscale := localQuartic_kernel_scale j ε τ x hτ.1
  change 𝓕⁻ (localQuarticMultiplier j ε τ) x = ((r⁻¹ : ℝ) : ℂ)^j*(a⁻¹ • 𝓕⁻ g (x/a)) at hscale
  rw [hscale,norm_mul,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),abs_of_pos (inv_pos.mpr ha)]
  have hz : δ/a ≤ |x/a| := by
    rw [abs_div,abs_of_pos ha]
    exact div_le_div_of_nonneg_right hx ha.le
  have hz₀ : 0 < δ/a := div_pos hδ ha
  have hbound : ‖𝓕⁻ g (x/a)‖ ≤ B/(δ/a)^n := by
    apply (le_div_iff₀ (pow_pos hz₀ n)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ hz₀.le hz n).trans (le_add_of_nonneg_left zero_le_one))
      (norm_nonneg _)).trans hb
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq
  change (r⁻¹)^j*a⁻¹*(B/(δ/a)^n) = C*r^(n-j-1)/δ^n
  have hN : n = (n-j-1)+(j+1) := by omega
  have hrN : r^n = r^(n-j-1)*(r^j*r) := by
    rw [←pow_succ,←pow_add,←hN]
  dsimp [a,C]
  rw [div_pow,mul_pow,hrN,inv_pow]
  field_simp [hr.ne',Real.pi_pos.ne',hδ.ne']


end KS.Stability
