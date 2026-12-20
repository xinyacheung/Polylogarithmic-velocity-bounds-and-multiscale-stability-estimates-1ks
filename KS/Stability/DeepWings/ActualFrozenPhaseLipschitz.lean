import KS.Stability.PhysicalSpace.SlopePDE
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Set Filter MeasureTheory SchwartzMap
open scoped Topology NNReal
namespace KS.Stability

/-- The frozen-phase derivative requires differentiability of the actual
cutoff and reference only at the tested time. Uniform local Lipschitz
control of the density suffices on the full physical isolation window. -/
theorem actual_deep_wing_frozen_phase_time_lip {ι : Type*} (φ : H1)
    (realφ : star (h1ToL2 φ)=h1ToL2 φ) {a b c d t : ℝ} (ap : 0<a)
    (cd : c≤d) (ht : t∈Ioo a b)
    (ζ ζt : ℝ → ℝ → ℝ) (S St : ι → ℝ → ℝ → ℝ) (i : ι) (K : ℝ≥0)
    (dz : ∀ x∈Icc c d,HasDerivAt (fun s => ζ s x) (ζt t x) t)
    (ds : ∀ x∈Icc c d,HasDerivAt (fun s => S i s x) (St i t x) t) :
    let U := physicalKSHeightSlope φ realφ
    let V := fun τ x => U τ x-S i τ x
    let F := fun τ x => ζ τ x*(V τ x)^2/2
    let jet := fun τ x => -(iteratedDeriv 4 (U τ) x)-iteratedDeriv 2 (U τ) x-U τ x*deriv (U τ) x
    let G := fun τ x => ζt τ x*(V τ x)^2/2+ζ τ x*V τ x*(jet τ x-St i τ x)
    let E := fun τ => sInf (range (fun q => ∫ x in c..d,ζ τ x*(U τ x-S q τ x)^2/2))
    ContinuousOn (Function.uncurry F) (Ioo a b ×ˢ Icc c d) →
    ContinuousOn (G t) (Icc c d) →
    (∀ x∈Icc c d,LipschitzOnWith K (fun τ => F τ x) (Ioo a b)) →
    (∀ τ∈Ioo a b,BddBelow (range (fun q => ∫ x in c..d,ζ τ x*(U τ x-S q τ x)^2/2))) →
    E t=(∫ x in c..d,F t x) →
    ∀ D,HasDerivAt E D t → D=∫ x in c..d,G t x := by
  intro U V F jet G E cF cG lip below touch D dE
  have fI (τ : ℝ) (hτ : τ∈Ioo a b) : IntervalIntegrable (F τ) volume c d :=
    (cF.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hτ,hx⟩)).intervalIntegrable_of_Icc cd
  have gI : IntervalIntegrable (G t) volume c d := cG.intervalIntegrable_of_Icc cd
  have df (x : ℝ) (hx : x∈Icc c d) : HasDerivAt (fun s => F s x) (G t x) t := by
    have d := (hasDerivAt_physicalKSHeightSlope_PDE φ realφ (ap.trans ht.1) x).fun_sub (ds x hx)
    have h := ((dz x hx).fun_mul (d.fun_pow 2)).div_const 2
    convert h using 1
    dsimp only [G,V,jet,U]
    ring
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
      (μ:=volume) (a:=c) (b:=d) (F:=F) (F':=G t) (x₀:=t) (s:=Ioo a b) (bound:=fun _ => (K:ℝ))
      (Ioo_mem_nhds ht.1 ht.2)
      (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
          exact (intervalIntegrable_iff.mp (fI τ hτ)).aestronglyMeasurable)
      (fI t ht) (intervalIntegrable_iff.mp gI).aestronglyMeasurable
      (Eventually.of_forall fun x hx => by
        have h := lip x (by simpa only [uIcc_of_le cd] using uIoc_subset_uIcc hx)
        have eq : Real.nnabs (K:ℝ)=K := by ext; simp
        rwa [eq])
      intervalIntegrable_const
      (Eventually.of_forall fun x hx => df x
        (by simpa only [uIcc_of_le cd] using uIoc_subset_uIcc hx))).2
  have hi : IsLocalMin (fun τ => (∫ x in c..d,F τ x)-E τ) t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    rw [touch,sub_self]
    have cmp : E τ≤∫ x in c..d,F τ x := csInf_le (below τ hτ) ⟨i,rfl⟩
    exact sub_nonneg.mpr cmp
  have h := hi.hasDerivAt_eq_zero (hd.fun_sub dE)
  linarith

end KS.Stability
