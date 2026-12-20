import KS.Stability.DeepWings.ActualPlatformFlux
import KS.Stability.Reverse.JointCenteredSample
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

noncomputable def macroFlankKernelMass (n:ℕ) : ℝ := ∫ u,|(schwartzDerivative n unitFlankKernel u).re|

theorem macro_flank_supported_integral {r:ℝ} (hr:r≠0) (n:ℕ) (x:ℝ) (F:ℝ→ℝ) (M:ℝ) (_mp:0≤M)
    (bound:∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |F y|≤M) :
    |∫ y,(schwartzDerivative n (physicalFlankKernel r hr) (x-y)).re*F y|≤
      M*(|r|⁻¹)^n*macroFlankKernelMass n := by
  let κ:=schwartzDerivative n (physicalFlankKernel r hr)
  let K:=fun y=>(κ (x-y)).re
  have I : Integrable K := ((centeredLinearizedHeightKernel κ x).integrable (μ:=volume)).re.congr
    (Eventually.of_forall (fun y=>by change (centeredLinearizedHeightKernel κ x y).re=K y;rw [centeredLinearizedHeightKernel_apply]))
  have J:=I.norm.const_mul M
  change |∫ y,K y*F y|≤_
  calc _≤∫ y,M*|K y|:=by
          rw [←Real.norm_eq_abs]
          apply norm_integral_le_of_norm_le J
          filter_upwards with y
          change ‖K y*F y‖≤M*‖K y‖
          rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs,mul_comm M]
          by_cases hy:r⁻¹*(x-y)∈Icc (1:ℝ) 2
          · exact mul_le_mul_of_nonneg_left (bound y hy) (abs_nonneg _)
          · have Z:K y=0:=by dsimp only [K,κ];rw [physicalFlankKernel_jet_support r hr n hy];rfl
            simp [Z]
       _ = _ := by
          rw [integral_const_mul,show (∫ y,|K y|)=(∫ y,|(κ y).re|) from integral_sub_left_eq_self (fun u:ℝ=>|(κ u).re|) volume x]
          change M*(∫ y,|(schwartzDerivative n (scaleFlankKernel unitFlankKernel r hr) y).re|)=_
          rw [scaleFlankKernel_real_jet_L1,mul_assoc];rfl

noncomputable def macroFlankJumpConstant : ℝ :=
  macroFlankKernelMass 4+macroFlankKernelMass 2+2*macroFlankKernelMass 1

theorem macroFlankJumpConstant_nonneg : 0≤macroFlankJumpConstant := by
  have m (n:ℕ):0≤macroFlankKernelMass n:=integral_nonneg (fun _=>abs_nonneg _)
  unfold macroFlankJumpConstant;linarith only [m 1,m 2,m 4]

theorem macro_flank_path_flux (φ:H1) (hφ:star (h1ToL2 φ)=h1ToL2 φ) {r t V:ℝ}
    (hr:r≠0) (large:1≤|r|) (v1:1≤V) (tp:0<t) (x speed platform:ℝ) (vel:|speed-platform|≤V)
    (cap:∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |physicalKSHeightSlope φ hφ t y-platform|≤V) :
    let ρ:=physicalFlankKernel r hr
    let A:=fun s z=>physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ z) s
    |deriv (fun s=>A s x) t+speed*deriv (A t) x|≤macroFlankJumpConstant*V^2/|r| := by
  intro ρ A
  let d:=fun y=>physicalKSHeightSlope φ hφ t y-platform
  let N:=fun n (F:ℝ→ℝ)=>∫ y,(schwartzDerivative n ρ (x-y)).re*F y
  let δ:=|r|⁻¹
  have v0:0≤V:=by linarith
  have d0:0≤δ:=by dsimp only [δ];positivity
  have d1:δ≤1:=inv_le_one_of_one_le₀ large
  have m (n:ℕ):0≤macroFlankKernelMass n:=integral_nonneg (fun _=>abs_nonneg _)
  have bd(n:ℕ) (hn:1≤n):|N n d|≤V*δ*macroFlankKernelMass n:=by
    apply (macro_flank_supported_integral hr n x d V v0 cap).trans
    have Z:δ^n≤δ:=(pow_le_pow_of_le_one d0 d1 hn).trans_eq (pow_one _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Z v0) (m n)
  have sq:|N 1 (fun y=>(d y)^2)|≤V^2*δ*macroFlankKernelMass 1:=by
    have hsq(y:ℝ) (hy:r⁻¹*(x-y)∈Icc (1:ℝ) 2):|(d y)^2|≤V^2:=by
      rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (cap y hy) _
    simpa only [pow_one] using macro_flank_supported_integral hr 1 x _ (V^2) (sq_nonneg _) hsq
  have F:=actual_deep_wing_sample_flux_about_platform φ hφ r hr tp x speed platform
  change _= -(N 4 d)-(N 2 d)+(speed-platform)*N 1 d-N 1 (fun y=>(d y)^2)/2 at F
  rw [F]
  have t1:=abs_sub (-(N 4 d)) (N 2 d)
  have t2:=abs_add_le (-(N 4 d)-N 2 d) ((speed-platform)*N 1 d)
  have t3:=abs_sub (-(N 4 d)-N 2 d+(speed-platform)*N 1 d) (N 1 (fun y=>(d y)^2)/2)
  rw [abs_neg] at t1
  rw [abs_mul] at t2
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at t3
  have T:=mul_le_mul vel (bd 1 (by decide)) (abs_nonneg _) v0
  have up : V≤V^2:=by nlinarith only [mul_nonneg v0 (sub_nonneg.mpr v1)]
  have up4:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up d0) (m 4)
  have up2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up d0) (m 2)
  have last : 0≤V^2*δ*macroFlankKernelMass 1:=mul_nonneg (mul_nonneg (sq_nonneg _) d0) (m 1)
  rw [show macroFlankJumpConstant*V^2/|r|=macroFlankJumpConstant*V^2*δ from div_eq_mul_inv ..]
  unfold macroFlankJumpConstant
  nlinarith only [t1,t2,t3,bd 4 (by decide),bd 2 (by decide),T,sq,up4,up2,last]

end KS.Stability
