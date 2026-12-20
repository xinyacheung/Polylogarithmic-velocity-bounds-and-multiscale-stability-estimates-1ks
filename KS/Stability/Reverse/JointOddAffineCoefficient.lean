import KS.Stability.Reverse.JointQuarticWaveForm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open Set Filter MeasureTheory SchwartzMap
open scoped Topology
namespace KS.Stability

/-- Exact reduction of the odd affine Schur denominator on the
positive-diffusion wave. The epsilon correction here comes from the
potential and survives removal of the bare gradient. -/
theorem reverse_joint_odd_affine_coefficient (Φ w : ℝ → ℝ) (ε winf : ℝ)
    (cΦ : ContDiff ℝ 1 Φ) (cw : ContDiff ℝ 4 w) (even : ∀ x,w (-x)=w x) :
    let V := fun x => (iteratedDeriv 4 w x+ε*iteratedDeriv 2 w x-deriv (w*Φ) x)/2
    let B := fun x => x^2*V x-2*iteratedDeriv 2 w x
    let M := fun x => x*(w x*Φ x+winf)+ε*(w x-winf)
    let G := fun x => (x^2*iteratedDeriv 3 w x-2*x*iteratedDeriv 2 w x-2*deriv w x+
      ε*(x^2*deriv w x-2*x*(w x-winf))-x^2*(w x*Φ x+winf))/2
    Tendsto G atTop (𝓝 0) → IntegrableOn B (Ioi 0) → IntegrableOn M (Ioi 0) →
      (∫ x in Ioi (0:ℝ),B x)=∫ x in Ioi (0:ℝ),M x := by
  intro V B M G lim iB iM
  have even' : (fun x => w (-x))=w := funext even
  have q₁ := iteratedDeriv_comp_neg 1 w 0
  rw [even'] at q₁
  norm_num [iteratedDeriv_one] at q₁
  have z : deriv w 0=0 := by linarith only [q₁]
  have der (x : ℝ) : HasDerivAt G (B x-M x) x := by
    have d₃ := (cw.differentiable_iteratedDeriv (m:=3) (by decide) x).hasDerivAt
    have d₂ := (cw.differentiable_iteratedDeriv (m:=2) (by decide) x).hasDerivAt
    have d₁ := (cw.differentiable_iteratedDeriv (m:=1) (by decide) x).hasDerivAt
    have dw := (cw.differentiable (by decide) x).hasDerivAt
    have dp := (cΦ.differentiable (by decide) x).hasDerivAt
    have id := hasDerivAt_id x
    have sq := id.pow 2
    have two := id.const_mul 2
    have A := ((sq.mul d₃).sub (two.mul d₂)).sub (d₁.const_mul 2)
    have E := ((sq.mul d₁).sub (two.mul (dw.sub_const winf))).const_mul ε
    have R := sq.mul ((dw.mul dp).add_const winf)
    have diff := ((A.add E).sub R).div_const 2
    convert diff using 1
    · funext y
      simp only [G,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,id_eq,iteratedDeriv_one]
      rfl
    · simp only [V,B,M,iteratedDeriv_succ,iteratedDeriv_zero,Pi.pow_apply,Pi.mul_apply,id_eq,((dw.mul dp).deriv),Nat.cast_ofNat,Nat.reduceSubDiff,pow_one]
      ring
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x (_ : x∈Ici (0:ℝ)) => der x) (iB.sub iM) lim
  change (∫ x in Ioi (0:ℝ),B x-M x)=0-G 0 at H
  rw [integral_sub iB iM] at H
  dsimp only [G] at H
  rw [z] at H
  linarith only [H]
end KS.Stability




