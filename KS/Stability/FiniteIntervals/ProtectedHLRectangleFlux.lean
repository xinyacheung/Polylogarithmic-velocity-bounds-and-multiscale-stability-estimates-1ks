import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter MeasureTheory
open scoped Topology

namespace KS.Stability

/-- Compact rectangle pairing with only the required separate partial
derivatives. In particular it does not demand a time derivative of the
third spatial derivative appearing in the entropy stress. -/
theorem finiteProtectedHL_zero_boundary_flux
    {a b u v : ℝ} (hab : a≤b) (huv : u≤v)
    (f g ft gx : ℝ → ℝ → ℝ)
    (hft : Integrable (Function.uncurry ft)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc u v))))
    (hft_slice : ∀ x∈Icc u v, IntervalIntegrable (fun t => ft t x) volume a b)
    (hgx_slice : ∀ t∈Icc a b, IntervalIntegrable (gx t) volume u v)
    (hdt : ∀ x∈Icc u v,∀ t∈Icc a b,HasDerivAt (fun s => f s x) (ft t x) t)
    (hdx : ∀ t∈Icc a b,∀ x∈Icc u v,HasDerivAt (g t) (gx t x) x)
    (hbt : ∀ x∈Icc u v,f b x=f a x)
    (hbx : ∀ t∈Icc a b,g t v=g t u) :
    (∫ t in a..b,∫ x in u..v,ft t x)=0 ∧
      (∫ t in a..b,∫ x in u..v,gx t x)=0 := by
  have hT (x : ℝ) (hx : x∈Icc u v) : (∫ t in a..b,ft t x)=0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hdt x hx t (by rwa [uIcc_of_le hab] at ht)) (hft_slice x hx)
    rw [hbt x hx,sub_self] at h
    exact h
  have hX (t : ℝ) (ht : t∈Icc a b) : (∫ x in u..v,gx t x)=0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hdx t ht x (by rwa [uIcc_of_le huv] at hx)) (hgx_slice t ht)
    rw [hbx t ht,sub_self] at h
    exact h
  constructor
  · have hswap : (∫ t in a..b,∫ x in u..v,ft t x)=
        ∫ x in u..v,∫ t in a..b,ft t x := by
      simp only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le huv]
      exact integral_integral_swap hft
    rw [hswap]
    calc
      _ = ∫ x in u..v,(0 : ℝ) := intervalIntegral.integral_congr
        (fun x hx => hT x (by rwa [uIcc_of_le huv] at hx))
      _ = 0 := by simp
  · calc
      _ = ∫ t in a..b,(0 : ℝ) := intervalIntegral.integral_congr
        (fun t ht => hX t (by rwa [uIcc_of_le hab] at ht))
      _ = 0 := by simp


end KS.Stability
