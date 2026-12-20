import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv

open MeasureTheory Set Filter
open scoped FourierTransform Topology

namespace KS.Stability

/-- An absolutely integrable speed bound in an actual time neighborhood
permits differentiation of a single Fourier mode. This is used on
compact cutoffs, with bounds taken only on their true spatial support. -/
theorem fourier_hasDerivAt_of_local_dominated {f f' : ℝ → ℝ → ℂ}
    {s : ℝ} {S : Set ℝ} {B : ℝ → ℝ} (hS : S ∈ 𝓝 s)
    (hf : ∀ t ∈ S, Integrable (f t)) (hf' : AEStronglyMeasurable (f' s) volume)
    (hB : Integrable B)
    (hbound : ∀ᵐ x ∂volume, ∀ t ∈ S, ‖f' t x‖ ≤ B x)
    (hd : ∀ᵐ x ∂volume, ∀ t ∈ S, HasDerivAt (fun r => f r x) (f' t x) t)
    (ξ : ℝ) :
    HasDerivAt (fun t => 𝓕 (f t) ξ) (𝓕 (f' s) ξ) s := by
  let c := fun x : ℝ => Complex.exp ((↑(-2*Real.pi*(x*ξ)) : ℂ)*Complex.I)
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hn (x : ℝ) : ‖c x‖ = 1 := by
    dsimp only [c]
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    simp
  have hrep (z : ℝ → ℂ) : 𝓕 z ξ = ∫ x,c x*z x := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    simp only [c,Real.inner_apply,smul_eq_mul]
  have hmf (t : ℝ) (ht : t ∈ S) : AEStronglyMeasurable (fun x => c x*f t x) volume :=
    hc.aestronglyMeasurable.mul (hf t ht).aestronglyMeasurable
  have hs : s ∈ S := mem_of_mem_nhds hS
  have hIf : Integrable (fun x => c x*f s x) := by
    apply (hf s hs).norm.mono' (hmf s hs)
    exact Eventually.of_forall fun x => by rw [norm_mul,hn,one_mul]
  have hG : AEStronglyMeasurable (fun x => c x*f' s x) volume :=
    hc.aestronglyMeasurable.mul hf'
  have hb : ∀ᵐ x ∂volume, ∀ t ∈ S, ‖c x*f' t x‖ ≤ B x := by
    filter_upwards [hbound] with x hx
    intro t ht
    rw [norm_mul,hn,one_mul]
    exact hx t ht
  have hD : ∀ᵐ x ∂volume, ∀ t ∈ S, HasDerivAt (fun r => c x*f r x) (c x*f' t x) t :=
    hd.mono fun x hx t ht => (hx t ht).const_mul (c x)
  simp_rw [hrep]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => c x*f t x) (F' := fun t x => c x*f' t x)
    hS ((show ∀ᶠ t in 𝓝 s, t ∈ S from hS).mono hmf) hIf hG hb hB hD).2

/-- Integrating factor for the genuine frequency ODE of the localized
linear plus forced quartic problem, preserving the actual left trace. -/
theorem complex_modal_Duhamel {ν a b : ℝ} (hab : a ≤ b) (w F : ℝ → ℂ)
    (hw : ContinuousOn w (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hD : ∀ t ∈ Ioo a b, HasDerivAt w (-(ν : ℂ)*w t+F t) t) :
    w b = (Real.exp (-ν*(b-a)) : ℂ)*w a +
      ∫ s in a..b, (Real.exp (-ν*(b-s)) : ℂ)*F s := by
  let k := fun s : ℝ => (Real.exp (ν*(s-b)) : ℂ)
  have hk : Continuous k := by dsimp [k]; fun_prop
  have hE (s : ℝ) : HasDerivAt k ((ν : ℂ)*k s) s := by
    have H := (((hasDerivAt_id s).sub_const b).const_mul ν).exp.ofReal_comp
    change HasDerivAt k (↑(Real.exp (ν*(s-b))*(ν*1)) : ℂ) s at H
    simpa only [k,mul_one,Complex.ofReal_mul,mul_comm] using H
  have hh (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => k s*w s) (k t*F t) t := by
    refine ((hE t).mul (hD t ht)).congr_deriv ?_
    ring
  have hI : IntervalIntegrable (fun t => k t*F t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hk.continuousOn.mul hF
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hk.continuousOn.mul hw) hh hI
  have hexp (t : ℝ) : k t = (Real.exp (-ν*(b-t)) : ℂ) := by
    have e : ν*(t-b) = -ν*(b-t) := by ring
    simp only [k,e]
  have hkB : k b = 1 := by simp [k]
  change (∫ y in a..b,k y*F y) = k b*w b-k a*w a at h
  rw [hkB,one_mul,hexp a] at h
  simp_rw [hexp] at h
  linear_combination -h


end KS.Stability
